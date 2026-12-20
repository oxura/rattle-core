// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The call that a checked operator makes if its test fails. It takes constants and, if the operator
//! has a location, the reference to its file. It doesn't return.

use super::Resolved;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::relaxed::CallLifetimes;
use crate::certificate::tables::CalleeRow;
use crate::handles::{Body, Statement};
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    /// Gives its step, and the proof of its goals. `allowed` shows that the function may do what it does.
    pub(crate) fn failure(
        &mut self,
        body: Body<'a>,
        name: &str,
        allowed: Expr<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let &[first, _] = body.own_points().as_slice() else {
            return self.unsupported("this checked operator");
        };
        let Statement::Call(variable, callee, operands) = self.function.statement(first) else {
            return self.unsupported("this checked operator");
        };

        let (x, mut regions) = (self.exprs, Vec::new());
        self.calling.described = CallLifetimes::new(&regions);
        self.begin_callee();
        self.calling.assumed = Some(Vec::new());
        let Resolved {
            called,
            code,
            meaning,
        } = self.resolve(callee)?;
        self.check_assumed(&called)?;
        let info = self.callee_info(code, &called)?;
        let row = CalleeRow {
            info: self.with_own_lifetimes(info, &mut regions),
            meaning,
        };

        let (arguments, passed) = self.arguments(&self.function.operands(operands))?;
        let mut values = Vec::new();
        for it in &passed {
            values.push(it.typed);
        }
        let ty = &self.variable_type(variable, &[]);
        let parts = [
            self.local(variable),
            self.kind(ty),
            x.number(self.callee_number(row)),
            x.list(&regions),
            arguments,
        ];
        Ok((
            x.call("call", &parts),
            self.never_returns(&called, name, values, ty, allowed),
        ))
    }

    fn never_returns(
        &mut self,
        called: &Called<'a>,
        name: &str,
        mut values: Vec<Typed<'a>>,
        ty: &Type<'a>,
        allowed: Expr<'a>,
    ) -> Expr<'a> {
        let (x, proof) = (self.exprs, self.exprs.hole());
        let outer = std::mem::replace(&mut self.state.rest.proof, proof);
        let bound_count = self.state.since_cut.bound.len();

        self.enter_under_locks(called.function);
        let asked = self.clause(called.function, "requires", &called.arguments, &values);
        let required = x.convert(asked.term, x.unit(), true);
        let mut decoded = Vec::new();
        for value in &values {
            decoded.push(value.term);
        }
        let ends = self.call_ends(called, name, &values, &decoded);
        let goals = self.guaranteed_goals(called, name, &values, [required, ends, allowed]);
        self.show_with_debts(name, goals);

        let (model, ensured) = (self.assume("returned"), self.assume("ensured"));
        values.push(Typed::fixed(self.decode(ty, model)));
        let claim = self.clause(called.function, "ensures", &called.arguments, &values);
        x.fill(
            self.state.rest.proof,
            x.call(
                "from_empty",
                &[x.convert(claim.term, claim.forward(x, ensured), false)],
            ),
        );
        self.state.rest.proof = outer;
        self.state.since_cut.bound.truncate(bound_count);
        x.at(proof)
    }
}
