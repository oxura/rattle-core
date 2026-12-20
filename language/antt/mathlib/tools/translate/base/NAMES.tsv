lean	pattern	part	antt	module	binders	forms	open
Eq	generic	main	Eqᵖ	ml.Base.Explicit	(A) (a) (b)	E	unfoldable
Eq.refl	generic	main	Eq-refl	ml.Base.Primitives	{α} (a)	N	shut
Eq.rec	generic	main	Eq-rec	ml.Base.Primitives	{α}+⦃cα⦄ {a} {motive} (m) {b} (t)	E	abbrev
Eq.rec	generic	K	Eq-rec_refl	ml.Base.Primitives	(α)+(cα) (a) (motive) (m) (t)	E	shut
Eq.rec	0_	main	Eq-rec⁰	ml.Base.Primitives	{α} {a} {motive} (m) {b} (t)	N	shut
Eq.ndrec	generic	main	Eq-ndrec	ml.Base.Primitives	{α}+⦃cα⦄ {a} {motive} (m) {b} (h)	E	abbrev
Eq.ndrec	0_	main	Eq-ndrec⁰	ml.Base.Primitives	{α} {a} {motive} (m) {b} (h)	N	shut
funext	generic	main	funext	ml.Base.Primitives	{α} {β} {f} {g} (h)	N	shut
HEq	generic	main	HEqᵖ	ml.Base.Logic	{α}+⦃c⦄ (a) {β}+⦃d⦄ (b)	E	shut
HEq.refl	generic	main	HEq-refl	ml.Base.Primitives	{α}+⦃cα⦄ (a)	N	shut
HEq.rec	generic	main	HEq-rec	ml.Base.Primitives	{α}+⦃cα⦄ {a} {motive} (m) {β}+⦃cβ⦄ {b} (t)	E	unfoldable
HEq.rec	generic	K	HEq-rec_refl	ml.Base.Primitives	(α)+(cα) (a) (motive) (m) (t)	E	shut
HEq.rec	_0	main	HEq-rec⁰	ml.Base.Primitives	{α} {a} {motive} (m) {β} {b} (t)	E	unfoldable
HEq.rec	_0	K	HEq-rec⁰_refl	ml.Base.Primitives	(α) (a) (motive) (m) (t)	E	shut
And	generic	main	Andᵖ	ml.Base.Explicit	(p) (q)	E	unfoldable
And.intro	generic	main	And-intro	ml.Base.Primitives	{a} {b} (left) (right)	N	shut
And.left	generic	main	And-left	ml.Base.Primitives	{a} {b} (self)	N	shut
And.right	generic	main	And-right	ml.Base.Primitives	{a} {b} (self)	N	shut
And.rec	generic	main	And-rec	ml.Base.Primitives	{a} {b} {motive} (intro) (t)	E	abbrev
Or	generic	main	Orᵖ	ml.Base.Explicit	(p) (q)	E	unfoldable
Or.inl	generic	main	Or-inl	ml.Base.Primitives	{a} {b} (h)	N	shut
Or.inr	generic	main	Or-inr	ml.Base.Primitives	{a} {b} (h)	N	shut
Or.rec	generic	main	Or-rec	ml.Base.Primitives	{a} {b} {motive} (inl) (inr) (t)	N	shut
Iff	generic	main	Iffᵖ	ml.Base.Explicit	(p) (q)	E	unfoldable
Iff.intro	generic	main	Iff-intro	ml.Base.Primitives	{a} {b} (mp) (mpr)	N	shut
Iff.mp	generic	main	Iff-mp	ml.Base.Primitives	{a} {b} (self) (h)	N	shut
Iff.mpr	generic	main	Iff-mpr	ml.Base.Primitives	{a} {b} (self) (h)	N	shut
Iff.rec	generic	main	Iff-rec	ml.Base.Primitives	{a} {b} {motive} (intro) (t)	E	abbrev
propext	generic	main	propext	ml.Base.Primitives	{a} {b} (h)	N	shut
Exists	generic	main	Existsᵖ	ml.Base.Explicit	(A) (P)	E	unfoldable
Exists.intro	generic	main	Exists-intro	ml.Base.Primitives	{α} {p} (w) (h)	N	shut
Exists.rec	generic	main	Exists-rec	ml.Base.Primitives	{α} {p} {motive} (intro) (t)	N	shut
Not	generic	main	Notᵖ	ml.Base.Explicit	(p)	E	abbrev
True	generic	main	Trueᵖ	ml.Base.Explicit		E	unfoldable
True.intro	generic	main	True-intro	ml.Base.Primitives		N	shut
True.rec	generic	main	True-rec	ml.Base.Primitives	{motive} (intro) (t)	E	abbrev
False	generic	main	Falseᵖ	ml.Base.Explicit		E	unfoldable
False.rec	generic	main	False-rec	ml.Base.Primitives	(motive) (t)	E	shut
Nonempty	generic	main	Nonemptyᵖ	ml.Base.Logic	(α)	E	shut
Nonempty.intro	generic	main	Nonempty-intro	ml.Base.Primitives	{α} (val)	N	shut
Nonempty.rec	generic	main	Nonempty-rec	ml.Base.Primitives	{α} {motive} (intro) (t)	N	shut
Classical.choice	generic	main	Classical-choice	ml.Base.Primitives	{α}+⦃cα⦄ (h)	E	shut
Acc	generic	main	Accᵖ	ml.Base.Primitives	{α} (r) (x)	E	shut
Acc.intro	generic	main	Acc-intro	ml.Base.Primitives	{α} {r} (x) (h)	N	shut
Acc.rec	generic	main	Acc-rec	ml.Base.Primitives	{α} {r} {motive} (intro) {a} (t)	E	shut
Acc.rec	generic	iota	Acc-rec_intro	ml.Base.Primitives	(α) (r) (motive) (intro) (x) (h) (t)	E	shut
Quot	generic	main	Quot	ml.Base.Quot	{α} (r)	E	abbrev
Quot	generic	coded	Quot-coded	ml.Base.Quot	{α}+⦃cα⦄ (r)	E	shut
Quot.mk	generic	main	Quot-mk	ml.Base.Quot	{α} (r) (a)	E	abbrev
Quot.lift	generic	main	Quot-lift	ml.Base.Quot	{α} {r} {β}+⦃cβ⦄ (f) (h) (q)	E	abbrev
Quot.ind	generic	main	Quot-ind	ml.Base.Quot	{α} {r} {β} (mk) (q)	N	shut
Quot.sound	generic	main	Quot-sound	ml.Base.Quot	{α} {r} {a} {b} (h)	N	shut
Quot.rec	generic	main	Quot-rec	ml.Base.Quot	{α}+⦃cα⦄ {r} {motive}+⦃cmotive⦄ (f) (h) (q)	E	abbrev
Quot	0	main	Quot⁰	ml.Base.Quot	{α} (r)	E	abbrev
Quot.mk	0	main	Quot-mk⁰	ml.Base.Quot	{α} (r) (a)	N	shut
Quot.lift	0_	main	Quot-lift⁰	ml.Base.Quot	{α} {r} {β} (f) (h) (q)	E	abbrev
Quot.ind	0	main	Quot-ind⁰	ml.Base.Quot	{α} {r} {β} (mk) (q)	N	shut
Quot.sound	0	main	Quot-sound⁰	ml.Base.Quot	{α} {r} {a} {b} (h)	N	shut
Nat	generic	main	ℕ	ml.Base.Data		E	data
Nat	generic	coded	ℕ_coded	ml.Base.Data		E	abbrev
Nat.zero	generic	main	zero	ml.Base.Data		E	con
Nat.succ	generic	main	suc	ml.Base.Data	(n)	E	con
Nat.rec	generic	main	Nat-rec	ml.Base.Data	{motive} (z) (s) (t)	E	abbrev
Bool	generic	main	Bool	ml.Base.Data		E	data
Bool	generic	coded	Bool-coded	ml.Base.Data		E	abbrev
Bool.false	generic	main	false	ml.Base.Data		E	con
Bool.true	generic	main	true	ml.Base.Data		E	con
Bool.rec	generic	main	Bool-rec	ml.Base.Data	{motive} (f) (t) (b)	E	abbrev
Prod	generic	main	Prod	ml.Base.Data	(α) (β)	E	abbrev
Prod	generic	coded	Prod-coded	ml.Base.Data	(α)+⦃cα⦄ (β)+⦃cβ⦄	E	abbrev
Prod	generic	fields	0,1	ml.Base.Data		E	con
Prod.mk	generic	main	Prod-mk	ml.Base.Data	{α} {β} (fst) (snd)	E	abbrev
Prod.fst	generic	main	Prod-fst	ml.Base.Data	{α} {β} (self)	E	abbrev
Prod.snd	generic	main	Prod-snd	ml.Base.Data	{α} {β} (self)	E	abbrev
Prod.rec	generic	main	Prod-rec	ml.Base.Data	{α} {β} {motive} (mk) (t)	E	abbrev
Nat.add	generic	main	Nat-add	ml.Base.Nat	(a) (b)	E	abbrev
Nat.add	generic	native	Nat-add_native	ml.Base.NatLaws	(a) (b)	E	shut
Nat.mul	generic	main	Nat-mul	ml.Base.Nat	(a) (b)	E	abbrev
Nat.mul	generic	native	Nat-mul_native	ml.Base.NatLaws	(a) (b)	E	shut
Nat.pow	generic	main	Nat-pow	ml.Base.Nat	(m) (n)	E	abbrev
Nat.pow	generic	native	Nat-pow_native	ml.Base.NatLaws	(m) (n)	E	shut
Nat.pred	generic	main	Nat-pred	ml.Base.Nat	(a)	E	abbrev
Nat.sub	generic	main	Nat-sub	ml.Base.Nat	(a) (b)	E	abbrev
Nat.sub	generic	native	Nat-sub_native	ml.Base.NatLaws	(a) (b)	E	shut
Nat.beq	generic	main	Nat-beq	ml.Base.Nat	(a) (b)	E	abbrev
Nat.beq	generic	native	Nat-beq_native	ml.Base.NatLaws	(a) (b)	E	shut
Nat.ble	generic	main	Nat-ble	ml.Base.Nat	(a) (b)	E	abbrev
Nat.ble	generic	native	Nat-ble_native	ml.Base.NatLaws	(a) (b)	E	shut
Nat.div	generic	main	Nat-div	ml.Base.Nat	(x) (y)	E	abbrev
Nat.modCore	generic	main	Nat-mod_core	ml.Base.Nat	(x) (y)	E	abbrev
Nat.shiftLeft	generic	main	Nat-shift_left	ml.Base.Nat	(n) (m)	E	abbrev
Nat.shiftLeft	generic	native	Nat-shift_left_native	ml.Base.NatLaws	(n) (m)	E	shut
Nat.shiftRight	generic	main	Nat-shift_right	ml.Base.Nat	(n) (m)	E	abbrev
Nat.shiftRight	generic	native	Nat-shift_right_native	ml.Base.NatLaws	(n) (m)	E	shut
Add	generic	main	Add	ml.Base.Notation	(α)	E	data
Add	generic	coded	Add-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Add	generic	fields	add	ml.Base.Classes		E	con
Add.mk	generic	main	Add-mk	ml.Base.Classes	{α} (f)	E	abbrev
Add.rec	generic	main	Add-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Mul	generic	main	Mul	ml.Base.Notation	(α)	E	data
Mul	generic	coded	Mul-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Mul	generic	fields	mul	ml.Base.Classes		E	con
Mul.mk	generic	main	Mul-mk	ml.Base.Classes	{α} (f)	E	abbrev
Mul.rec	generic	main	Mul-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Sub	generic	main	Sub	ml.Base.Notation	(α)	E	data
Sub	generic	coded	Sub-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Sub	generic	fields	sub	ml.Base.Classes		E	con
Sub.mk	generic	main	Sub-mk	ml.Base.Classes	{α} (f)	E	abbrev
Sub.rec	generic	main	Sub-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Div	generic	main	Div	ml.Base.Notation	(α)	E	data
Div	generic	coded	Div-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Div	generic	fields	div	ml.Base.Classes		E	con
Div.mk	generic	main	Div-mk	ml.Base.Classes	{α} (f)	E	abbrev
Div.rec	generic	main	Div-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Mod	generic	main	Mod	ml.Base.Notation	(α)	E	data
Mod	generic	coded	Mod-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Mod	generic	fields	«mod»	ml.Base.Classes		E	con
Mod.mk	generic	main	Mod-mk	ml.Base.Classes	{α} (f)	E	abbrev
Mod.rec	generic	main	Mod-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Neg	generic	main	Neg	ml.Base.Notation	(α)	E	data
Neg	generic	coded	Neg-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Neg	generic	fields	neg	ml.Base.Classes		E	con
Neg.mk	generic	main	Neg-mk	ml.Base.Classes	{α} (f)	E	abbrev
Neg.rec	generic	main	Neg-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Inv	generic	main	Inv	ml.Base.Notation	(α)	E	data
Inv	generic	coded	Inv-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Inv	generic	fields	inv	ml.Base.Classes		E	con
Inv.mk	generic	main	Inv-mk	ml.Base.Classes	{α} (f)	E	abbrev
Inv.rec	generic	main	Inv-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Zero	generic	main	Zero	ml.Base.Notation	(α)	E	data
Zero	generic	coded	Zero-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Zero	generic	fields	zero	ml.Base.Classes		E	con
Zero.mk	generic	main	Zero-mk	ml.Base.Classes	{α} (f)	E	abbrev
Zero.rec	generic	main	Zero-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
One	generic	main	One	ml.Base.Notation	(α)	E	data
One	generic	coded	One-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
One	generic	fields	one	ml.Base.Classes		E	con
One.mk	generic	main	One-mk	ml.Base.Classes	{α} (f)	E	abbrev
One.rec	generic	main	One-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
SMul	generic	main	SMul	ml.Base.Notation	(M) (α)	E	data
SMul	generic	coded	SMul-coded	ml.Base.Notation	{M}+⦃a⦄ {α}+⦃b⦄	E	shut
SMul	generic	fields	smul	ml.Base.Classes		E	con
SMul.mk	generic	main	SMul-mk	ml.Base.Classes	{M} {α} (f)	E	abbrev
SMul.rec	generic	main	SMul-rec	ml.Base.Classes	{M} {α} {motive} (mk) (t)	E	abbrev
VAdd	generic	main	VAdd	ml.Base.Notation	(G) (P)	E	data
VAdd	generic	coded	VAdd-coded	ml.Base.Notation	{G}+⦃a⦄ {P}+⦃b⦄	E	shut
VAdd	generic	fields	vadd	ml.Base.Classes		E	con
VAdd.mk	generic	main	VAdd-mk	ml.Base.Classes	{G} {P} (f)	E	abbrev
VAdd.rec	generic	main	VAdd-rec	ml.Base.Classes	{G} {P} {motive} (mk) (t)	E	abbrev
Pow	generic	main	Pow	ml.Base.Notation	(α) (β)	E	data
Pow	generic	coded	Pow-coded	ml.Base.Notation	{α}+⦃a⦄ {β}+⦃b⦄	E	shut
Pow	generic	fields	pow	ml.Base.Classes		E	con
Pow.mk	generic	main	Pow-mk	ml.Base.Classes	{α} {β} (f)	E	abbrev
Pow.rec	generic	main	Pow-rec	ml.Base.Classes	{α} {β} {motive} (mk) (t)	E	abbrev
Union	generic	main	Union	ml.Base.Notation	(α)	E	data
Union	generic	coded	Union-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Union	generic	fields	union	ml.Base.Classes		E	con
Union.mk	generic	main	Union-mk	ml.Base.Classes	{α} (f)	E	abbrev
Union.rec	generic	main	Union-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Inter	generic	main	Inter	ml.Base.Notation	(α)	E	data
Inter	generic	coded	Inter-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Inter	generic	fields	inter	ml.Base.Classes		E	con
Inter.mk	generic	main	Inter-mk	ml.Base.Classes	{α} (f)	E	abbrev
Inter.rec	generic	main	Inter-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
SDiff	generic	main	SDiff	ml.Base.Notation	(α)	E	data
SDiff	generic	coded	SDiff-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
SDiff	generic	fields	sdiff	ml.Base.Classes		E	con
SDiff.mk	generic	main	SDiff-mk	ml.Base.Classes	{α} (f)	E	abbrev
SDiff.rec	generic	main	SDiff-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
EmptyCollection	generic	main	EmptyCollection	ml.Base.Notation	(α)	E	data
EmptyCollection	generic	coded	EmptyCollection-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
EmptyCollection	generic	fields	empty_collection	ml.Base.Classes		E	con
EmptyCollection.mk	generic	main	EmptyCollection-mk	ml.Base.Classes	{α} (f)	E	abbrev
EmptyCollection.rec	generic	main	EmptyCollection-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Insert	generic	main	Insert	ml.Base.Notation	(α) (γ)	E	data
Insert	generic	coded	Insert-coded	ml.Base.Notation	{α}+⦃a⦄ {γ}+⦃b⦄	E	shut
Insert	generic	fields	insert	ml.Base.Classes		E	con
Insert.mk	generic	main	Insert-mk	ml.Base.Classes	{α} {γ} (f)	E	abbrev
Insert.rec	generic	main	Insert-rec	ml.Base.Classes	{α} {γ} {motive} (mk) (t)	E	abbrev
Singleton	generic	main	Singleton	ml.Base.Notation	(α) (β)	E	data
Singleton	generic	coded	Singleton-coded	ml.Base.Notation	{α}+⦃a⦄ {β}+⦃b⦄	E	shut
Singleton	generic	fields	singleton	ml.Base.Classes		E	con
Singleton.mk	generic	main	Singleton-mk	ml.Base.Classes	{α} {β} (f)	E	abbrev
Singleton.rec	generic	main	Singleton-rec	ml.Base.Classes	{α} {β} {motive} (mk) (t)	E	abbrev
Max	generic	main	Max	ml.Base.Notation	(α)	E	data
Max	generic	coded	Max-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Max	generic	fields	max	ml.Base.Classes		E	con
Max.mk	generic	main	Max-mk	ml.Base.Classes	{α} (f)	E	abbrev
Max.rec	generic	main	Max-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Min	generic	main	Min	ml.Base.Notation	(α)	E	data
Min	generic	coded	Min-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Min	generic	fields	min	ml.Base.Classes		E	con
Min.mk	generic	main	Min-mk	ml.Base.Classes	{α} (f)	E	abbrev
Min.rec	generic	main	Min-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
NatCast	generic	main	NatCast	ml.Base.Notation	(α)	E	data
NatCast	generic	coded	NatCast-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
NatCast	generic	fields	nat_cast	ml.Base.Classes		E	con
NatCast.mk	generic	main	NatCast-mk	ml.Base.Classes	{α} (f)	E	abbrev
NatCast.rec	generic	main	NatCast-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
IntCast	generic	main	IntCast	ml.Base.Notation	(α)	E	data
IntCast	generic	coded	IntCast-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
IntCast	generic	fields	int_cast	ml.Base.Classes		E	con
IntCast.mk	generic	main	IntCast-mk	ml.Base.Classes	{α} (f)	E	abbrev
IntCast.rec	generic	main	IntCast-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Append	generic	main	Append	ml.Base.Notation	(α)	E	data
Append	generic	coded	Append-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Append	generic	fields	append	ml.Base.Classes		E	con
Append.mk	generic	main	Append-mk	ml.Base.Classes	{α} (f)	E	abbrev
Append.rec	generic	main	Append-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
LE	generic	main	LE	ml.Base.Notation	(α)	E	data
LE	generic	coded	LE-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
LE	generic	fields	le	ml.Base.Classes		E	con
LE.mk	generic	main	LE-mk	ml.Base.Classes	{α} (f)	E	abbrev
LE.rec	generic	main	LE-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
LT	generic	main	LT	ml.Base.Notation	(α)	E	data
LT	generic	coded	LT-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
LT	generic	fields	lt	ml.Base.Classes		E	con
LT.mk	generic	main	LT-mk	ml.Base.Classes	{α} (f)	E	abbrev
LT.rec	generic	main	LT-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Dvd	generic	main	Dvd	ml.Base.Notation	(α)	E	data
Dvd	generic	coded	Dvd-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
Dvd	generic	fields	dvd	ml.Base.Classes		E	con
Dvd.mk	generic	main	Dvd-mk	ml.Base.Classes	{α} (f)	E	abbrev
Dvd.rec	generic	main	Dvd-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
HasSubset	generic	main	HasSubset	ml.Base.Notation	(α)	E	data
HasSubset	generic	coded	HasSubset-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
HasSubset	generic	fields	subset	ml.Base.Classes		E	con
HasSubset.mk	generic	main	HasSubset-mk	ml.Base.Classes	{α} (f)	E	abbrev
HasSubset.rec	generic	main	HasSubset-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
HasSSubset	generic	main	HasSSubset	ml.Base.Notation	(α)	E	data
HasSSubset	generic	coded	HasSSubset-coded	ml.Base.Notation	{α}+⦃a⦄	E	shut
HasSSubset	generic	fields	ssubset	ml.Base.Classes		E	con
HasSSubset.mk	generic	main	HasSSubset-mk	ml.Base.Classes	{α} (f)	E	abbrev
HasSSubset.rec	generic	main	HasSSubset-rec	ml.Base.Classes	{α} {motive} (mk) (t)	E	abbrev
Membership	generic	main	Membership	ml.Base.Notation	(α) (γ)	E	data
Membership	generic	coded	Membership-coded	ml.Base.Notation	{α}+⦃a⦄ {γ}+⦃b⦄	E	shut
Membership	generic	fields	mem	ml.Base.Classes		E	con
Membership.mk	generic	main	Membership-mk	ml.Base.Classes	{α} {γ} (f)	E	abbrev
Membership.rec	generic	main	Membership-rec	ml.Base.Classes	{α} {γ} {motive} (mk) (t)	E	abbrev
OfNat	generic	main	OfNat	ml.Base.Notation	(α) (n)	E	data
OfNat	generic	coded	OfNat-coded	ml.Base.Notation	{α}+⦃a⦄ {n}	E	shut
OfNat	generic	fields	of_nat	ml.Base.Classes		E	con
OfNat.mk	generic	main	OfNat-mk	ml.Base.Classes	{α} {n} (f)	E	abbrev
OfNat.rec	generic	main	OfNat-rec	ml.Base.Classes	{α} {n} {motive} (mk) (t)	E	abbrev
LE.le	generic	main	◌≤ᵖ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
LE.le	generic	form	◌≤◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	data
LT.lt	generic	main	◌<ᵖ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
LT.lt	generic	form	◌<◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	data
Dvd.dvd	generic	main	◌∣ᵖ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
Dvd.dvd	generic	form	◌∣◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	data
HasSubset.Subset	generic	main	◌⊆ₗᵖ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
HasSubset.Subset	generic	form	◌⊆ₗ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	data
HasSSubset.SSubset	generic	main	◌⊂ₗᵖ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
HasSSubset.SSubset	generic	form	◌⊂ₗ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	data
GE.ge	generic	main	◌≥ᵖ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
GE.ge	generic	form	◌≥◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
GT.gt	generic	main	◌>ᵖ◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
GT.gt	generic	form	◌>◌	ml.Base.Notation	{α} ⦃i⦄ (a) (b)	E	abbrev
Membership.mem	generic	main	Membership-memᵖ	ml.Base.Classes	{α} {γ} ⦃i⦄ (s) (a)	E	abbrev
Membership.mem	generic	form	Membership-mem	ml.Base.Classes	{α} {γ} ⦃i⦄ (s) (a)	E	data
Int	generic	main	ℤ	ml.Base.Int		E	data
Int	generic	coded	ℤ_coded	ml.Base.Int		E	abbrev
Int.ofNat	generic	main	Int-of_nat	ml.Base.Classes	(a)	E	abbrev
Int.negSucc	generic	main	Int-neg_succ	ml.Base.Classes	(a)	E	abbrev
Int.rec	generic	main	Int-rec	ml.Base.Classes	{motive} (p) (n) (t)	E	abbrev
rfl	generic	main	rfl	ml.Base.Lemmas	{α} {a}	N	shut
Eq.symm	generic	main	Eq-symm	ml.Base.Lemmas	{α} {a} {b} (h)	N	shut
Eq.trans	generic	main	Eq-trans	ml.Base.Lemmas	{α} {a} {b} {c} (h₁) (h₂)	N	shut
Eq.subst	generic	main	Eq-subst	ml.Base.Lemmas	{α} {motive} {a} {b} (h₁) (h₂)	N	shut
Eq.substr	generic	main	Eq-substr	ml.Base.Lemmas	{α} {p} {a} {b} (h₁) (h₂)	N	shut
congrArg	generic	main	congr_arg	ml.Base.Lemmas	{α} {β} {a₁} {a₂} (f) (h)	N	shut
congr_arg	generic	main	congr_arg	ml.Base.Lemmas	{α} {β} {a₁} {a₂} (f) (h)	N	shut
congr	generic	main	congr	ml.Base.Lemmas	{α} {β} {f₁} {f₂} {a₁} {a₂} (h₁) (h₂)	N	shut
congrFun	generic	main	congr_fun	ml.Base.Lemmas	{α} {β} {f} {g} (h) (a)	N	shut
congr_fun	generic	main	congr_fun	ml.Base.Lemmas	{α} {β} {f} {g} (h) (a)	N	shut
congrFun'	generic	main	congr_fun'	ml.Base.Lemmas	{α} {β} {f} {g} (h) (a)	N	shut
Eq.mp	0	main	Eq-mp⁰	ml.Base.Lemmas	{α} {β} (h) (a)	N	shut
Eq.mpr	0	main	Eq-mpr⁰	ml.Base.Lemmas	{α} {β} (h) (b)	N	shut
cast	0	main	cast⁰	ml.Base.Lemmas	{α} {β} (h) (a)	N	shut
Eq.casesOn	0_	main	Eq-cases_on⁰	ml.Base.Lemmas	{α} {a} {motive} {b} (t) (m)	N	shut
Eq.recOn	0_	main	Eq-cases_on⁰	ml.Base.Lemmas	{α} {a} {motive} {b} (t) (m)	N	shut
Eq.ndrecOn	0_	main	Eq-ndrec_on⁰	ml.Base.Lemmas	{α} {a} {motive} {b} (h) (m)	N	shut
Eq.ndrec_symm	0_	main	Eq-ndrec_symm⁰	ml.Base.Lemmas	{α} {a} {motive} (m) {b} (h)	N	shut
eq_comm	generic	main	eq_comm	ml.Base.Lemmas	{α} {a} {b}	N	shut
Ne	generic	main	◌≢ᵖ◌	ml.Base.Logic	{A} (a) (b)	E	abbrev
Ne.symm	generic	main	Ne-symm	ml.Base.Lemmas	{α} {a} {b} (h)	N	shut
ne_eq	generic	main	ne_eq	ml.Base.Lemmas	{α} (a) (b)	N	shut
eq_of_heq	generic	main	eq_of_heq	ml.Base.Lemmas	{α}+⦃cα⦄ {a} {a'} (h)	N	shut
heq_of_eq	generic	main	heq_of_eq	ml.Base.Lemmas	{α}+⦃cα⦄ {a} {a'} (h)	N	shut
trivial	generic	main	trivial	ml.Base.Lemmas		N	shut
of_eq_true	generic	main	of_eq_true	ml.Base.Lemmas	{p} (h)	N	shut
eq_true	generic	main	eq_true	ml.Base.Lemmas	{p} (h)	N	shut
eq_false	generic	main	eq_false	ml.Base.Lemmas	{p} (h)	N	shut
eq_false'	generic	main	eq_false	ml.Base.Lemmas	{p} (h)	N	shut
of_eq_false	generic	main	of_eq_false	ml.Base.Lemmas	{p} (h)	N	shut
eq_self	generic	main	eq_self	ml.Base.Lemmas	{α} (a)	N	shut
implies_congr	00	main	implies_congr⁰⁰	ml.Base.Lemmas	{p₁} {p₂} {q₁} {q₂} (h₁) (h₂)	N	shut
implies_congr	_0	main	implies_congr⁰	ml.Base.Lemmas	{p₁}+⦃cp₁⦄ {p₂}+⦃cp₂⦄ {q₁} {q₂} (h₁) (h₂)	N	shut
implies_congr_left	00	main	implies_congr_left⁰⁰	ml.Base.Lemmas	{p₁} {p₂} {q} (h)	N	shut
implies_congr_right	_0	main	implies_congr_right⁰	ml.Base.Lemmas	{p} {q₁} {q₂} (h)	N	shut
forall_congr	generic	main	forall_congr	ml.Base.Lemmas	{α} {p} {q} (h)	N	shut
pi_congr	_0	main	pi_congr⁰	ml.Base.Lemmas	{α} {β} {β'} (h)	N	shut
forall_congr'	generic	main	forall_congr'	ml.Base.Lemmas	{α} {p} {q} (h)	N	shut
Exists.imp	generic	main	Exists-imp	ml.Base.Lemmas	{α} {p} {q} (h) (e)	N	shut
exists_congr	generic	main	exists_congr	ml.Base.Lemmas	{α} {p} {q} (h)	N	shut
Exists.elim	generic	main	Exists-elim	ml.Base.Lemmas	{α} {p} {b} (h₁) (h₂)	N	shut
Exists.casesOn	generic	main	Exists-cases_on	ml.Base.Lemmas	{α} {p} {motive} (t) (intro)	N	shut
Exists.recOn	generic	main	Exists-cases_on	ml.Base.Lemmas	{α} {p} {motive} (t) (intro)	N	shut
Nonempty.casesOn	generic	main	Nonempty-cases_on	ml.Base.Lemmas	{α} {motive} (t) (intro)	N	shut
Nonempty.recOn	generic	main	Nonempty-cases_on	ml.Base.Lemmas	{α} {motive} (t) (intro)	N	shut
Nonempty.elim	generic	main	Nonempty-elim	ml.Base.Lemmas	{α} {p} (h₁) (h₂)	N	shut
And.rec	0	main	And-rec⁰	ml.Base.Lemmas	{a} {b} {motive} (intro) (t)	N	shut
And.casesOn	0	main	And-cases_on⁰	ml.Base.Lemmas	{a} {b} {motive} (t) (intro)	N	shut
And.recOn	0	main	And-cases_on⁰	ml.Base.Lemmas	{a} {b} {motive} (t) (intro)	N	shut
Iff.rec	0	main	Iff-rec⁰	ml.Base.Lemmas	{a} {b} {motive} (intro) (t)	N	shut
Iff.casesOn	0	main	Iff-cases_on⁰	ml.Base.Lemmas	{a} {b} {motive} (t) (intro)	N	shut
Iff.recOn	0	main	Iff-cases_on⁰	ml.Base.Lemmas	{a} {b} {motive} (t) (intro)	N	shut
False.rec	0	main	False-rec⁰	ml.Base.Lemmas	(motive) (t)	N	shut
False.casesOn	0	main	False-rec⁰	ml.Base.Lemmas	(motive) (t)	N	shut
False.recOn	0	main	False-rec⁰	ml.Base.Lemmas	(motive) (t)	N	shut
False.elim	generic	main	False-elim	ml.Base.Lemmas	{C} (h)	E	abbrev
False.elim	0	main	False-elim⁰	ml.Base.Lemmas	{C} (h)	N	shut
absurd	generic	main	absurd'	ml.Base.Lemmas	{a} {b} (h₁) (h₂)	E	abbrev
absurd	0	main	absurd⁰	ml.Base.Lemmas	{a} {b} (h₁) (h₂)	N	shut
Iff.refl	generic	main	Iff-refl	ml.Base.Lemmas	(a)	N	shut
Iff.rfl	generic	main	Iff-rfl	ml.Base.Lemmas	{a}	N	shut
Iff.symm	generic	main	Iff-symm	ml.Base.Lemmas	{a} {b} (h)	N	shut
Iff.trans	generic	main	Iff-trans	ml.Base.Lemmas	{a} {b} {c} (h₁) (h₂)	N	shut
Iff.of_eq	generic	main	Iff-of_eq	ml.Base.Lemmas	{a} {b} (h)	N	shut
Eq.to_iff	generic	main	Iff-of_eq	ml.Base.Lemmas	{a} {b} (h)	N	shut
iff_of_eq	generic	main	Iff-of_eq	ml.Base.Lemmas	{a} {b} (h)	N	shut
noConfusion_of_Nat	generic	main	no_confusion_of_nat	ml.Base.Lemmas	{α} (f) {a} {b} (h)	N	shut
le_of_le_of_eq	generic	main	le_of_le_of_eq	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
LE.le.trans_eq	generic	main	le_of_le_of_eq	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
le_of_eq_of_le	generic	main	le_of_eq_of_le	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
Eq.trans_le	generic	main	le_of_eq_of_le	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
lt_of_lt_of_eq	generic	main	lt_of_lt_of_eq	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
LT.lt.trans_eq	generic	main	lt_of_lt_of_eq	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
lt_of_eq_of_lt	generic	main	lt_of_eq_of_lt	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
Eq.trans_lt	generic	main	lt_of_eq_of_lt	ml.Base.Lemmas	{α} {a} {b} {c} ⦃i⦄ (h₁) (h₂)	N	shut
congrArg₂	generic	main	congr_arg₂	ml.Base.Lemmas	{α} {β} {γ} (f) {x} {x'} {y} {y'} (hx) (hy)	N	shut
congr_arg₂	generic	main	congr_arg₂	ml.Base.Lemmas	{α} {β} {γ} (f) {x} {x'} {y} {y'} (hx) (hy)	N	shut
funext_iff	generic	main	funext_iff	ml.Base.Lemmas	{α} {β} {f} {g}	N	shut
have_congr'	generic	main	have_congr'	ml.Base.Lemmas	{α} {β} {a} {a'} {f} {f'} (h₁) (h₂)	N	shut
have_body_congr'	generic	main	have_body_congr'	ml.Base.Lemmas	{α} {β} (a) {f} {f'} (h)	N	shut
Quot.inductionOn	generic	main	Quot-induction_on	ml.Base.Lemmas	{α} {r} {motive} (q) (h)	N	shut
Classical.em	generic	main	Classical-em	ml.Base.Lemmas	(p)	N	shut
Nat.add.nat	generic	main	Nat-add-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.add.nat_eq	generic	main	Nat-add-nat_eq	ml.Base.NatLaws		N	shut
Nat.sub.nat	generic	main	Nat-sub-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.sub.nat_eq	generic	main	Nat-sub-nat_eq	ml.Base.NatLaws		N	shut
Nat.mul.nat	generic	main	Nat-mul-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.mul.nat_eq	generic	main	Nat-mul-nat_eq	ml.Base.NatLaws		N	shut
Nat.pow.nat	generic	main	Nat-pow-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.pow.nat_eq	generic	main	Nat-pow-nat_eq	ml.Base.NatLaws		N	shut
Nat.shiftLeft.nat	generic	main	Nat-shift_left-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.shiftLeft.nat_eq	generic	main	Nat-shift_left-nat_eq	ml.Base.NatLaws		N	shut
Nat.shiftRight.nat	generic	main	Nat-shift_right-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.shiftRight.nat_eq	generic	main	Nat-shift_right-nat_eq	ml.Base.NatLaws		N	shut
Nat.beq.nat	generic	main	Nat-beq-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.beq.nat_eq	generic	main	Nat-beq-nat_eq	ml.Base.NatLaws		N	shut
Nat.ble.nat	generic	main	Nat-ble-nat	ml.Base.NatLaws	(a) (b)	E	abbrev
Nat.ble.nat_eq	generic	main	Nat-ble-nat_eq	ml.Base.NatLaws		N	shut
TrBase.div_steps	generic	main	div_steps	ml.Base.NatLaws	(x) (y)	N	shut
TrBase.mod_steps	generic	main	mod_steps	ml.Base.NatLaws	(x) (y)	N	shut
TrBase.mod_below	generic	main	mod_below	ml.Base.NatLaws	(x) (y) (h)	N	shut
TrBase.drop_proof	generic	main	drop_proof	ml.Base.NatLaws	{α} (M) (e) (t) (b) (h)	N	shut
