// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The machine that interleaves a program's threads. See `Machine.antt` and `Thread.antt`.

ghost {
  from Rattle.interpreter.specs.Holding use
    CanCall, CanInvoke, CanResume, Fits, Gives, Grows, IsSettled, Owns
};
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk, OnOk };

pub(crate) mod atomics;
pub(crate) mod clock;
pub(crate) mod freeze;
pub(crate) mod history;
pub(crate) mod lazy_statics;
pub(crate) mod memory;
pub(crate) mod platform;
pub(crate) mod statics;
pub(crate) mod symbols;
pub(crate) mod view;
pub(crate) mod world;

use crate::choices::Choices;
use crate::denotation::context::Evaluator;
use crate::denotation::frame::{Frame, Invocation, Next};
use crate::language::value::{Callee, Value};
use crate::machine::lazy_statics::LazyStatics;
use crate::machine::view::{ThreadId, View};
use crate::machine::world::{Spawned, World};
use crate::outcome::{Fault, Outcome, require};
use crate::program::Program;
use crate::run::{BacktraceLine, Computation, Options, Run};
use crate::types::Types;
use base::ItemId;
use layout::Concrete;
use limits::Limit;
use mir::{AbortKind, PackedDeclaration, Ty};
use std::mem;

#[derive(Drop)]
#[partial]
struct Thread<'a> {
    /// The innermost comes last. A thread with none has ended.
    frames: Vec<Frame<'a>>,
    /// What it has seen. The history holds this during the thread's turn.
    view: View,
}

#[derive(Drop)]
#[partial]
pub(crate) struct Machine<'a> {
    program: &'a Program,
    evaluator: Evaluator<'a>,
    threads: Vec<Thread<'a>>,
    steps_left: u64,
    max_call_depth: usize,
    has_inputs: bool,
}

impl<'a> Machine<'a> {
    pub(crate) fn new(program: &'a Program, options: &Options, steps: u64) -> Self
        ensures { result.threads ≡ [] }
    {
        Machine {
            program,
            evaluator: Evaluator {
                types: Types::new(program.items(), options.limits.max_interpreted_elements),
                program,
                world: World::new(options),
                decoded: 0,
            },
            threads: Vec::new(),
            steps_left: steps,
            max_call_depth: options.limits.max_interpreted_call_depth,
            has_inputs: options.has_inputs,
        }
    }

    pub(crate) fn run(mut self, entry: ItemId, arguments: &[u128]) -> Run
        requires { self.threads ≡ [] }
    {
        let outcome = self.run_to_end(entry, arguments);
        self.report(outcome)
    }

    pub(crate) fn compute(
        mut self,
        entry: ItemId,
        id: ItemId,
        writable: bool,
        statics: &mut LazyStatics,
    ) -> Computation
        requires { self.threads ≡ [] }
    {
        let steps = self.steps_left;
        self.evaluator.world.is_computing = true;
        mem::swap(statics, &mut self.evaluator.world.memory.lazy);
        let value = self.run_and_freeze(entry, id, writable);
        mem::swap(statics, &mut self.evaluator.world.memory.lazy);
        Computation {
            value,
            steps: steps.saturating_sub(self.steps_left),
            calls: self.calls(),
            has_chosen_nan: self.evaluator.world.choices.has_chosen_nan,
        }
    }

    fn calls(&self) -> Vec<String> {
        let mut names = Vec::new();
        if let Some(thread) = self.threads.get(self.evaluator.world.me) {
            for frame in thread
                .frames
                .iter()
                .rev()
                .take(limits::MAX_BACKTRACE_FRAMES)
            {
                names.push(String::from(frame.name()));
            }
        }
        names
    }

    fn run_and_freeze(
        &mut self,
        entry: ItemId,
        id: ItemId,
        writable: bool,
    ) -> Result<PackedDeclaration, Outcome>
        requires { self.old.threads ≡ [] }
    {
        let outcome = self.run_to_end(entry, &[]);
        if let Some(limit) = self.limit_reached(outcome, Limit::ConstantSteps) {
            return Err(Outcome::Reached(limit));
        }
        let value = self.evaluator.types.take_returned().ok_or(outcome)?;
        let ty = self.first_call(entry, &[])?.result;

        // A `const` block that each use runs again is computed as `[block; 0]`, so freezing can't see
        // a pointer to its temporary.
        require(
            self.evaluator.world.omits_temporary != Some(ty),
            Fault::UseAfterFree,
        )?;

        let (_, source) = self.program.function(entry)?;
        freeze::freeze(&mut self.evaluator, id, writable, &source, ty, &value)
    }

    fn run_to_end(&mut self, entry: ItemId, arguments: &[u128]) -> Outcome
        requires { self.old.threads ≡ [] }
    {
        let mut state = self.start(entry, arguments);
        loop {
            match state {
                Ok(()) => state = self.take_turn(),
                Err(outcome) => return outcome,
            }
        }
    }

    fn start<level l>(&mut self, entry: ItemId, arguments: &[u128]) -> Result<(), Outcome>
        logic l
        requires { self.old.threads ≡ [] }
        ensures { OnOk result (All ((CanResume {l}) self.new.evaluator.types) self.new.threads) }
    {
        if self.has_inputs {
            self.evaluator.world.add_empty_inputs()?;
        }

        let statics = if self.evaluator.world.is_computing {
            Vec::new()
        } else {
            self.program.statics()
        };
        for item in statics.iter() {
            self.evaluator.place_static(item)?;
        }
        for item in statics {
            self.evaluator.initialize_static(item)?;
        }

        let invocation = self.first_call(entry, arguments)?;
        self.add_thread(invocation, View::default())
    }

    /// The call that passes these bits at the entry's own types.
    fn first_call<level l>(&mut self, entry: ItemId, bits: &[u128]) -> Result<Invocation, Outcome>
        logic l
        ensures {
            (self.new.threads ≡ self.old.threads)
            × (Gives {l}) self.old.evaluator.types self.new.evaluator.types
                (λ known it. (CanInvoke {l}) known it × (Owns {l}) known it.result)
                result
        }
    {
        let (_, function) = self.program.function(entry)?;
        let context = self
            .evaluator
            .item_context(function.generics.terms.clone())?;
        require(
            function.parameters.len() == bits.len(),
            Fault::WrongArguments,
        )?;

        let mut arguments = Vec::new();
        for (ty, bits) in function.parameters.clone().zip(bits) {
            arguments.push(self.evaluator.scalar_value(context.concrete(ty)?, *bits)?);
        }

        let callee = Callee {
            id: entry,
            generic_args: Vec::new(),
        };
        Ok(Invocation {
            callee,
            arguments,
            result: context.concrete(function.result)?,
        })
    }

    fn add_thread<level l>(&mut self, invocation: Invocation, view: View) -> Result<(), Outcome>
        logic l
        requires {
            All ((CanResume {l}) self.old.evaluator.types) self.old.threads
            × (CanInvoke {l}) self.old.evaluator.types invocation
        }
        ensures main { length self.old.threads ≤ length self.new.threads }
        ensures holds {
            OnOk result (All ((CanResume {l}) self.new.evaluator.types) self.new.threads)
        }
    {
        let mut thread = Thread {
            frames: Vec::new(),
            view,
        };
        thread.call(self.program, &mut self.evaluator, invocation)?;
        self.threads.push(thread);
        Ok(())
    }

    /// Any thread that hasn't ended, even one that is asleep.
    fn choose_thread(&mut self) -> Result<ThreadId, Outcome>
        ensures main { IfOk result (λ id. id < length self.new.threads) }
        ensures holds {
            (self.new.threads ≡ self.old.threads)
            × (self.new.evaluator.types ≡ self.old.evaluator.types)
        }
    {
        let mut alive = Vec::new();
        for id in 0..self.threads.len() {
            if !self.threads[id].frames.is_empty() {
                alive.push(id);
            }
        }

        let world = &mut self.evaluator.world;
        if alive.len() <= world.blocked_count() {
            return Err(Outcome::Deadlocked);
        }
        if alive.len() <= world.sleepers.len() {
            world.skip_to_first_deadline();
        }
        Ok(alive[world.choices.below(alive.len())])
    }

    /// Runs one thread for a while. Short turns interleave finely, and long ones let a thread get
    /// far ahead.
    fn take_turn<level l>(&mut self) -> Result<(), Outcome>
        logic l
        requires { All ((CanResume {l}) self.old.evaluator.types) self.old.threads }
        ensures { OnOk result (All ((CanResume {l}) self.new.evaluator.types) self.new.threads) }
    {
        let me = self.choose_thread()?;
        self.evaluator.world.switch_to(me);

        let choices = &mut self.evaluator.world.choices;
        let longest = if choices.one_in(4) {
            limits::LONG_TURN_STEPS
        } else {
            limits::SHORT_TURN_STEPS
        };
        let length = choices.below(longest) + 1;
        self.evaluator.world.pass_steps(length);

        self.swap_view(me);
        for _ in 0..length {
            let thread = &mut self.threads[me];
            if thread.frames.is_empty() || self.evaluator.world.is_asleep(me) {
                break;
            }
            self.steps_left = self.steps_left.checked_sub(1).ok_or(Outcome::OutOfSteps)?;
            thread.step(self.program, &mut self.evaluator, self.max_call_depth)?;

            if let Some(spawned) = self.evaluator.types.take_spawned() {
                self.start_spawned(spawned)?;
            }
        }
        self.swap_view(me);
        Ok(())
    }

    fn swap_view<level l>(&mut self, id: ThreadId)
        logic l
        requires given { id < length self.old.threads }
        requires holds { All ((CanResume {l}) self.old.evaluator.types) self.old.threads }
        ensures main { length self.old.threads ≤ length self.new.threads }
        ensures holds { All ((CanResume {l}) self.new.evaluator.types) self.new.threads }
    {
        let view = &mut self.threads[id].view;
        self.evaluator.world.history.swap_view(view);
    }

    /// A thread's function takes one pointer and returns `()`.
    fn start_spawned<level l>(&mut self, spawned: Spawned) -> Result<(), Outcome>
        logic l
        requires {
            All ((CanResume {l}) self.old.evaluator.types) self.old.threads
            × (CanCall {l}) self.old.evaluator.types spawned.callee
        }
        ensures main { length self.old.threads ≤ length self.new.threads }
        ensures holds {
            OnOk result (All ((CanResume {l}) self.new.evaluator.types) self.new.threads)
        }
    {
        let invocation = Invocation {
            callee: spawned.callee,
            arguments: vec![Value::Pointer(spawned.argument)],
            result: Concrete::scalar(Ty::Unit),
        };
        self.add_thread(invocation, spawned.view)
    }

    /// The backtrace is of the thread that ended the run, or of every thread if none did.
    fn report(&self, outcome: Outcome) -> Run {
        let shows_all = matches!(outcome, Outcome::Deadlocked | Outcome::OutOfSteps);

        let mut backtrace = Vec::new();
        for (id, thread) in self.threads.iter().enumerate() {
            if shows_all || id == self.evaluator.world.me {
                for frame in thread
                    .frames
                    .iter()
                    .rev()
                    .take(limits::MAX_BACKTRACE_FRAMES)
                {
                    backtrace.push(BacktraceLine::new(id, frame));
                }
            }
        }
        let reached = self.limit_reached(outcome, Limit::InterpretedSteps);
        Run::new(outcome, reached, &self.evaluator.world, backtrace)
    }

    /// A refused block counts even if the program went on.
    fn limit_reached(&self, outcome: Outcome, on_steps: Limit) -> Option<Limit> {
        let me = self.threads.get(self.evaluator.world.me);
        match outcome {
            _ if self.evaluator.world.memory.has_refused() => Some(Limit::InterpretedBlockBytes),
            Outcome::OutOfSteps => Some(on_steps),
            Outcome::NoRoomForArray => Some(Limit::InterpretedElements),
            Outcome::TooComplex | Outcome::Aborted(AbortKind::TableOverflow) => Some(
                Limit::HeldTypes,
            ),
            Outcome::Aborted(AbortKind::StackOverflow) if me?.frames.len() >= self.max_call_depth =>
                Some(Limit::InterpretedCallDepth),
            _ => None,
        }
    }
}

fn returned(value: &Value, choices: &mut Choices) -> Outcome {
    match value {
        Value::Float(float) => Outcome::Returned(float.choose_bits(choices) as u128),
        _ => match value.bits() {
            Some(bits) => Outcome::Returned(bits),
            None => Outcome::ReturnedNonScalar,
        },
    }
}

impl<'a> Thread<'a> {
    fn step<level l>(
        &mut self,
        program: &'a Program,
        evaluator: &mut Evaluator<'_>,
        max_call_depth: usize,
    ) -> Result<(), Outcome>
        logic l
        requires given { 0 < length self.old.frames }
        requires holds { (CanResume {l}) evaluator.old.types self.old }
        ensures {
            OnOk result (
              (Grows {l}) evaluator.old.types evaluator.new.types
              × (CanResume {l}) evaluator.new.types self.new)
        }
    {
        let frame = self.frames.last_mut().unwrap();
        match frame.step(evaluator)? {
            Next::Continue => Ok(()),
            Next::Call(_) if self.frames.len() >= max_call_depth => Err(Outcome::Aborted(
                AbortKind::StackOverflow,
            )),
            Next::Call(invocation) => self.call(program, evaluator, invocation),
            Next::Return(value) => self.return_value(evaluator, value),
        }
    }

    fn call<level l>(
        &mut self,
        program: &'a Program,
        evaluator: &mut Evaluator<'_>,
        invocation: Invocation,
    ) -> Result<(), Outcome>
        logic l
        requires {
            (CanResume {l}) evaluator.old.types self.old × (CanInvoke {l}) evaluator.old.types invocation
        }
        ensures {
            OnOk result (
              (Grows {l}) evaluator.old.types evaluator.new.types
              × (CanResume {l}) evaluator.new.types self.new)
        }
    {
        self.frames
            .push(Frame::enter(evaluator, program, invocation)?);
        Ok(())
    }

    /// Any thread can end the program, but only the first does so by returning.
    fn return_value<level l>(
        &mut self,
        evaluator: &mut Evaluator<'_>,
        value: Value,
    ) -> Result<(), Outcome>
        logic l
        requires {
            (CanResume {l}) evaluator.old.types self.old
            × (Fits {l}) evaluator.old.types value
            × (IsSettled {l}) evaluator.old.types value
        }
        ensures {
            OnOk result (
              (Grows {l}) evaluator.old.types evaluator.new.types
              × (CanResume {l}) evaluator.new.types self.new)
        }
    {
        self.frames.pop();
        match self.frames.last_mut() {
            Some(caller) => caller.finish_call(evaluator, value),
            None if evaluator.world.me == 0 => {
                let outcome = returned(&value, &mut evaluator.world.choices);
                evaluator.types.keep_returned(value);
                Err(outcome)
            }
            None => Ok(evaluator.world.free_thread_locals()?),
        }
    }
}
