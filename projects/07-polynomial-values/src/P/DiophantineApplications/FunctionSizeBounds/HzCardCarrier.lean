module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition6

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset

section Values
variable {L L' F : Type} [Field L] [Field L'] [Field F]

private theorem pointEq {z : PointImpl L F} {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [PointImpl.val, h]

private theorem evalIdentity_13 (z : PointImpl L F) (y : z.A) : z.val (y : L) = z.φ y := pointEq y.2

private theorem addNePadicValRat {z : PointImpl L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [pointEq (z.A.add_mem ha hb), pointEq ha, pointEq hb, ← map_add]; rfl

private theorem algebraMapInProof_2 {z : PointImpl L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [pointEq (z.A.mul_mem ha hb), pointEq ha, pointEq hb, ← map_mul]; rfl

private theorem mapNegNegMemEq {z : PointImpl L F} {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [pointEq (z.A.neg_mem ha), pointEq ha, ← map_neg]; rfl

private theorem valueEqZero_2 (z : PointImpl L F) : z.val 0 = 0 := by
  rw [pointEq z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem valuationEqOne (z : PointImpl L F) : z.val 1 = 1 := by
  rw [pointEq z.A.one_mem, ← map_one z.φ]; rfl

private theorem eqOrNeInvZeroEq {z : PointImpl L F} {a : L} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have hNeInProof : a ≠ 0 := by rintro rfl; exact h0 (valueEqZero_2 z)
  have h := algebraMapInProof_2 ha ha'
  rw [mul_inv_cancel₀ hNeInProof, valuationEqOne] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem detEqMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (z : PointImpl L F) (N : Matrix ι ι L)
    (h : ∀ i j, N i j ∈ z.A) : z.val N.det = (Matrix.of fun i j => z.val (N i j)).det := by
  let N₀ : Matrix ι ι z.A := Matrix.of fun i j => ⟨N i j, h i j⟩
  have hN : N = z.A.subtype.mapMatrix N₀ := by ext i j; rfl
  have hvImpl : (Matrix.of fun i j => z.val (N i j)) = z.φ.mapMatrix N₀ := by
    ext i j; exact pointEq (h i j)
  rw [hvImpl, ← RingHom.map_det, hN, ← RingHom.map_det]
  exact evalIdentity_13 z _

private theorem prodIdentity_4 {ι : Type} [Fintype ι] (z : PointImpl L F) (f : ι → L) (h : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have hf : ∏ i, f i = z.A.subtype (∏ i, (⟨f i, h i⟩ : z.A)) := by rw [map_prod]; rfl
  rw [hf]
  refine (evalIdentity_13 z _).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (pointEq (h i)).symm

private def subringInProof_357 (z : PointImpl L F) (z' : PointImpl L' F) (ψ : L →+* L') : Subring L where
  carrier := {a | a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1,
    by rw [map_mul]; exact z'.A.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul, algebraMapInProof_2 ha.2.1 hb.2.1, algebraMapInProof_2 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [map_one]; exact z'.A.one_mem, by rw [map_one, valuationEqOne, valuationEqOne]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1,
    by rw [map_add]; exact z'.A.add_mem ha.2.1 hb.2.1,
    by rw [map_add, addNePadicValRat ha.2.1 hb.2.1, addNePadicValRat ha.1 hb.1, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [map_zero]; exact z'.A.zero_mem,
    by rw [map_zero, valueEqZero_2, valueEqZero_2]⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by rw [map_neg]; exact z'.A.neg_mem ha.2.1,
    by rw [map_neg, mapNegNegMemEq ha.2.1, mapNegNegMemEq ha.1, ha.2.2]⟩

private theorem subringIff_31 {z : PointImpl L F} {z' : PointImpl L' F} {ψ : L →+* L'} {a : L} :
    a ∈ subringInProof_357 z z' ψ ↔ a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a := Iff.rfl

private theorem subringMembership_104 {z : PointImpl L F} {z' : PointImpl L' F} {ψ : L →+* L'}
    (hz : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hz' : ∀ a ∈ z'.A, z'.val a ≠ 0 → a⁻¹ ∈ z'.A)
    {a : L} (ha : a ∈ subringInProof_357 z z' ψ) (h0 : z.val a ≠ 0) : a⁻¹ ∈ subringInProof_357 z z' ψ := by
  obtain ⟨h1, h2, h3⟩ := subringIff_31.1 ha
  have h0Impl : z'.val (ψ a) ≠ 0 := h3 ▸ h0
  have i1Impl := hz a h1 h0
  have i2Impl := hz' _ h2 h0Impl
  refine subringIff_31.2 ⟨i1Impl, by rw [map_inv₀]; exact i2Impl, ?_⟩
  rw [map_inv₀, eqOrNeInvZeroEq h2 i2Impl h0Impl, eqOrNeInvZeroEq h1 i1Impl h0, h3]

end Values

section Algebra

private theorem detMemS_7 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A = S.subtype.mapMatrix A₀ := by ext i j; rfl
  rw [hA, ← RingHom.map_det]
  exact (A₀.det).2

private theorem sMembership_44 {R ι : Type} [Field R] [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A.adjugate = S.subtype.mapMatrix A₀.adjugate := by
    rw [RingHom.map_adjugate]; congr 1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hA]
  exact S.mul_mem hd (A₀.adjugate i j).2

private theorem mapMatrixIdentity_37 {R R' ι : Type} [Field R] [Field R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R')
    (A : Matrix ι ι R) (i j : ι) : (f.mapMatrix A)⁻¹ i j = f (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  simp [Ring.inverse_eq_inv', map_inv₀]

private theorem finset_sum_derivation_apply {k L ι : Type} [Field k] [Field L] [Algebra k L] (s : Finset ι)
    (c : ι → L) (d : ι → Derivation k L L) (g : L) :
    (∑ j ∈ s, c j • d j) g = ∑ j ∈ s, c j * d j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

private theorem subringMembership_85 {k L : Type} [Field k] [Field L] [Algebra k L]
    (d : Derivation k L L) (s : Set L) (hs : ∀ g ∈ s, d g ∈ Subring.closure s) :
    ∀ g ∈ Subring.closure s, d g ∈ Subring.closure s := by
  intro g hg
  induction hg using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem powerSeriesIff_2 {S σ : Type} [CommRing S] (R : Subring S) (p : MvPolynomial σ S) :
    p ∈ (MvPolynomial.map R.subtype).range ↔ ∀ β, p.coeff β ∈ R := by
  constructor
  · rintro ⟨p₀, rfl⟩ β
    rw [MvPolynomial.coeff_map]
    exact (p₀.coeff β).2
  · intro h
    refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β ⟨p.coeff β, h β⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff p

private theorem filterEqMvPolynomial {R S A J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S)
    (v : J → A → R) (H : MvPolynomial A R) :
    filterInProof_3 (fun j a => f (v j a)) (MvPolynomial.map f H) = MvPolynomial.map f
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [filterInProof_3]
  | add p r hp hr =>
    simp only [filterInProof_3] at hp hr ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hr]
  | mul_X p a hp =>
    simp only [filterInProof_3] at hp ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X]
    simp [map_sum]

private theorem coeffIdentity_86 {L F A : Type} [Field L] [Field F] (z : PointImpl L F)
    (H : MvPolynomial A L)
    (β : A →₀ ℕ) : (onePointZMod_6 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [onePointZMod_6, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, valueEqZero_2]

end Algebra

section Transport
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {P' : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι')}
  (ψ : P.L →+* P'.L)

private theorem matrixEqMapMatrix_3 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) :
    (Matrix.of fun j b => inlIdentity P' (.inl j) b) =
      ψ.mapMatrix (Matrix.of fun j b => inlIdentity P (.inl j) b) := by
  ext j b
  simp [inlIdentity, hx]

private theorem aevalIffIdentity_22 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (a : 𝓑.CardCarrier) (g : P.L) :
    aevalIff_8 P' a (ψ g) = ψ (aevalIff_8 P a g) := by
  rw [aevalIff_8, aevalIff_8, finset_sum_derivation_apply, finset_sum_derivation_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hpd, matrixEqMapMatrix_3 ψ hx, mapMatrixIdentity_37]

private theorem mvPolynomialIdentity_523 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (p : MvPolynomial 𝓑.CardCarrier P.L) :
    MvPolynomial.map ψ (mvPolynomialCardCarrier_2 P p) = mvPolynomialCardCarrier_2 P' (MvPolynomial.map ψ p) := by
  simp only [mvPolynomialCardCarrier_2, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_monomial,
    MvPolynomial.support_map_of_injective _ ψ.injective, MvPolynomial.coeff_map, aevalIffIdentity_22 ψ hx hpd]

private theorem mvPolynomialIdentity_466 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (m : ℕ)
    (p : MvPolynomial 𝓑.CardCarrier P.L) :
    MvPolynomial.map ψ ((mvPolynomialCardCarrier_2 P)^[m] p) = (mvPolynomialCardCarrier_2 P')^[m] (MvPolynomial.map ψ p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mvPolynomialIdentity_523 ψ hx hpd]

private theorem mvPolynomialEqCoeff_41 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (f : P.L) (m : ℕ) :
    MvPolynomial.map ψ (coeffImpl P f m) = coeffImpl P' (ψ f) m := by
  rw [coeffImpl, coeffImpl, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, mvPolynomialIdentity_466 ψ hx hpd, MvPolynomial.map_C, map_inv₀, map_natCast]

private theorem mapProdEq (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) (e : ℕ) :
    ψ (formallyUnramifiedIdeal P e) = formallyUnramifiedIdeal P' e := by
  simp [formallyUnramifiedIdeal, map_prod, hx]

private theorem mvPolynomialIdentity_324 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (e D : ℕ) :
    mvPolynomialCardCarrier P' e D = MvPolynomial.map ψ (mvPolynomialCardCarrier P e D) := by
  rw [mvPolynomialCardCarrier, mvPolynomialCardCarrier, matrixDet_7, matrixDet_7, RingHom.map_det, ← mapProdEq ψ hx, ← mapProdEq ψ hx,
    ← map_div₀]
  congr 1
  ext i j
  simp [mvPolynomialEqCoeff_41 ψ hx hpd]

end Transport

section CoprimeCardCondition
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {ι : Type}
  [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (q : 𝓑.CardCarrier → pointsImpl F K)

private theorem fMembership_10 {O : pointsImpl F K} {f : K} (h : valueImpl O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [valueImpl, hf])

private def inlInProof_44 : Set P.L :=
  {g | ∃ j f, f ∈ (q j).1 ∧ g = P.x (.inl j) f} ∪ Set.range (algebraMap F P.L)

private def subringInProof_485 : Subring P.L := Subring.closure (inlInProof_44 P q)

private def subringInProof_463 : Subring P.L :=
  Subring.closure (inlInProof_44 P q ∪ {((Matrix.of fun j b => inlIdentity P (.inl j) b).det)⁻¹, (formallyUnramifiedIdeal P 0)⁻¹})

variable {P q}

private theorem inlMemSubring_3 {j : 𝓑.CardCarrier} {f : K} (hf : f ∈ (q j).1) :
    P.x (.inl j) f ∈ subringInProof_485 P q :=
  Subring.subset_closure (Or.inl ⟨j, f, hf, rfl⟩)

private theorem algebraMapMemSubring_6 (c : F) : algebraMap F P.L c ∈ subringInProof_485 P q :=
  Subring.subset_closure (Or.inr ⟨c, rfl⟩)

private theorem lastBound : subringInProof_485 P q ≤ subringInProof_463 P q :=
  Subring.closure_mono Set.subset_union_left

private theorem matrixMemSubring (hs : ∀ j b, 𝓑.s b ∈ (q j).1) :
    (Matrix.of fun j b => inlIdentity P (.inl j) b).det ∈ subringInProof_485 P q :=
  detMemS_7 _ _ fun j b => inlMemSubring_3 (hs j b)

private theorem subringMembership_70 (ht : ∀ j, 𝓑.t ∈ (q j).1) (e : ℕ) : formallyUnramifiedIdeal P e ∈ subringInProof_485 P q :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (inlMemSubring_3 (ht j))

private theorem inlMemSubring_4 (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.CardCarrier) :
    ∀ g ∈ subringInProof_485 P q, P.pd (.inl j) g ∈ subringInProof_485 P q := by
  refine subringMembership_85 _ _ ?_
  rintro g (⟨j', f, hf, rfl⟩ | ⟨c, rfl⟩)
  · rw [P.hEqInProof]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact inlMemSubring_3 (hD j f hf)
    · exact zero_mem _
  · rw [Derivation.map_algebraMap]
    exact zero_mem _

private theorem pderivMemSupported (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.CardCarrier) :
    ∀ g ∈ subringInProof_463 P q, P.pd (.inl j) g ∈ subringInProof_463 P q := by
  have key : ∀ u ∈ subringInProof_485 P q, u⁻¹ ∈ subringInProof_463 P q → P.pd (.inl j) u⁻¹ ∈ subringInProof_463 P q := by
    intro u hu hu'
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu' 2)) (lastBound (inlMemSubring_4 hD j u hu))
  refine subringMembership_85 _ _ ?_
  rintro g (hg | hg)
  · exact lastBound (inlMemSubring_4 hD j g (Subring.subset_closure hg))
  · rcases hg with rfl | rfl
    · exact key _ (matrixMemSubring hs) (Subring.subset_closure (Or.inr (Or.inl rfl)))
    · exact key _ (subringMembership_70 ht 0) (Subring.subset_closure (Or.inr (Or.inr rfl)))

private theorem matrixMemSubring_2 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (a j : 𝓑.CardCarrier) :
    (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j ∈ subringInProof_463 P q :=
  sMembership_44 _ _ (fun j b => lastBound (inlMemSubring_3 (hs j b)))
    (Subring.subset_closure (Or.inr (Or.inl rfl))) a j

private theorem aevalIffMemSubring (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (a : 𝓑.CardCarrier) {g : P.L} (hg : g ∈ subringInProof_463 P q) :
    aevalIff_8 P a g ∈ subringInProof_463 P q := by
  rw [aevalIff_8, finset_sum_derivation_apply]
  exact sum_mem fun j _ => mul_mem (matrixMemSubring_2 hs a j) (pderivMemSupported hs ht hD j g hg)

private theorem mvPolynomialMembership_25 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {p : MvPolynomial 𝓑.CardCarrier P.L}
    (hp : p ∈ (MvPolynomial.map (subringInProof_463 P q).subtype).range) :
    mvPolynomialCardCarrier_2 P p ∈ (MvPolynomial.map (subringInProof_463 P q).subtype).range := by
  have hc := (powerSeriesIff_2 _ _).1 hp
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
    (sum_mem fun β _ => ⟨MvPolynomial.monomial β ⟨_, aevalIffMemSubring hs ht hD a (hc β)⟩, ?_⟩)
  rw [MvPolynomial.map_monomial]
  rfl

private theorem coeffMemMvPolynomial (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {g : P.L} (hg : g ∈ subringInProof_463 P q) (m : ℕ) :
    coeffImpl P g m ∈ (MvPolynomial.map (subringInProof_463 P q).subtype).range := by
  have hC : ∀ c (hc : c ∈ subringInProof_463 P q),
      MvPolynomial.C c ∈ (MvPolynomial.map (σ := 𝓑.CardCarrier) (subringInProof_463 P q).subtype).range :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hfac : ((m.factorial : P.L))⁻¹ ∈ subringInProof_463 P q := by
    have h : ((m.factorial : P.L))⁻¹ = algebraMap F P.L ((m.factorial : F))⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [h]
    exact lastBound (algebraMapMemSubring_6 _)
  rw [coeffImpl, MvPolynomial.smul_eq_C_mul]
  have hitImpl : ∀ n, (mvPolynomialCardCarrier_2 P)^[n] (MvPolynomial.C g) ∈
      (MvPolynomial.map (subringInProof_463 P q).subtype).range := by
    intro n
    induction n with
    | zero => exact hC g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mvPolynomialMembership_25 hs ht hD ih
  exact mul_mem (hC _ hfac) (hitImpl m)

private theorem mvPolynomialMembership_59 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (e D : ℕ) :
    mvPolynomialCardCarrier P e D ∈ (MvPolynomial.map (subringInProof_463 P q).subtype).range := by
  have hg : formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0 ∈ subringInProof_463 P q := by
    rw [div_eq_mul_inv]
    exact mul_mem (lastBound (subringMembership_70 ht e)) (Subring.subset_closure (Or.inr (Or.inr rfl)))
  exact detMemS_7 _ _ fun i j => coeffMemMvPolynomial hs ht hD hg _

end CoprimeCardCondition

section Agree
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {P' : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι')}
  {q : 𝓑.CardCarrier → pointsImpl F K} {r : ι → pointsImpl F K} {r' : ι' → pointsImpl F K}
  {z : PointImpl P.L F} {z' : PointImpl P'.L F}
  (ψ : P.L →ₐ[F] P'.L)

private theorem subringBound_24 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : DerivationPointPointsErrData P z (Sum.elim q r)) (hz' : DerivationPointPointsErrData P' z' (Sum.elim q r')) :
    subringInProof_485 P q ≤ subringInProof_357 z z' ψ.toRingHom := by
  refine Subring.closure_le.2 ?_
  rintro g (⟨j, f, hf, rfl⟩ | ⟨c, rfl⟩)
  · have h1 := hz.mem (.inl j) f hf
    have h2 := hz'.mem (.inl j) f hf
    refine subringIff_31.2 ⟨h1.1, ?_, ?_⟩
    · simpa [hx] using h2.1
    · simpa [hx, h1.2] using h2.2
  · refine subringIff_31.2 ⟨(hz.const c).1, ?_, ?_⟩
    · simpa using (hz'.const c).1
    · simpa [(hz.const c).2] using (hz'.const c).2

private theorem subringBound_22 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : DerivationPointPointsErrData P z (Sum.elim q r)) (hz' : DerivationPointPointsErrData P' z' (Sum.elim q r')) (hN : ConstAlgebraMapClosedNData 𝓑 q)
    (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1) :
    subringInProof_463 P q ≤ subringInProof_357 z z' ψ.toRingHom := by
  have hb := subringBound_24 ψ hx hz hz'
  refine Subring.closure_le.2 ?_
  rintro g (hg | hg)
  · exact hb (Subring.subset_closure hg)
  · rcases hg with rfl | rfl
    · refine subringMembership_104 hz.inv hz'.inv (hb (matrixMemSubring hs)) ?_
      rw [detEqMatrix z (Matrix.of fun j b => inlIdentity P (.inl j) b)
        fun j b => (hz.mem (.inl j) _ (hs j b)).1]
      have he : (Matrix.of fun j b => z.val (Matrix.of (fun j b => inlIdentity P (.inl j) b) j b)) =
          Matrix.of fun j b => valueImpl (q j) (𝓑.s b) := by
        ext j b
        exact (hz.mem (.inl j) _ (hs j b)).2
      rw [he]
      exact hN.2.2
    · refine subringMembership_104 hz.inv hz'.inv (hb (subringMembership_70 ht 0)) ?_
      have hm : ∀ j, ((0 : ℕ) : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j =>
        z.A.sub_mem (by simp) (hz.mem (.inl j) _ (ht j)).1
      rw [formallyUnramifiedIdeal, prodIdentity_4 z _ hm, Finset.prod_ne_zero_iff]
      intro j _
      rw [Nat.cast_zero, zero_sub, mapNegNegMemEq (hz.mem (.inl j) _ (ht j)).1,
        (hz.mem (.inl j) _ (ht j)).2, neg_ne_zero]
      simpa using hN.2.1 j 0 (Nat.zero_le _)

end Agree

private def emptyInProof_7 (ι M : Type) : ι ⊕ Empty ↪ ι ⊕ M :=
  Function.Embedding.sumMap (Function.Embedding.refl ι) ⟨Empty.elim, fun a => a.elim⟩

public theorem hzCardCarrier : NumberFieldCardCarrierCondition_6 := by
  intro F K _ _ _ _ 𝓑 q M _ _ x P z P' z' supportRenameOfInjective hD hN hs hsx hz hz' e D β
  obtain ⟨ψ, hIdealIdentity_3, hPderivIdentity_5, -⟩ := supportRenameOfInjective F K 𝓑.D (𝓑.CardCarrier ⊕ Empty) (𝓑.CardCarrier ⊕ M) P P'
    (emptyInProof_7 𝓑.CardCarrier M)
  have hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f := fun j f => hIdealIdentity_3 (.inl j) f
  have hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g) := fun j g => hPderivIdentity_5 (.inl j) g
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j =>
    fMembership_10 (by simpa using hN.2.1 j 0 (Nat.zero_le _))
  have hle := subringBound_22 ψ hx hz hz' hN hs ht
  obtain ⟨H₀, memSpanPair⟩ := mvPolynomialMembership_59 hs ht hD e D (P := P)
  let matrixInProof_953 : subringInProof_463 P q →+* z'.A :=
    (ψ.toRingHom.comp (subringInProof_463 P q).subtype).codRestrict z'.A
      fun g => (subringIff_31.1 (hle g.2)).2.1
  let w : M → 𝓑.CardCarrier → z'.A := fun i a => ⟨inlIdentity P' (.inr i) a, (hz'.mem (.inr i) _ (hsx i a)).1⟩
  have hP' : mvPolynomialCardCarrier P' e D = MvPolynomial.map z'.A.subtype (MvPolynomial.map matrixInProof_953 H₀) := by
    rw [mvPolynomialIdentity_324 ψ.toRingHom hx hpd, ← memSpanPair, MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hL : filterInProof_3 (fun i => inlIdentity P' (.inr i)) (mvPolynomialCardCarrier P' e D) = MvPolynomial.map z'.A.subtype
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map matrixInProof_953 H₀)) := by
    rw [hP']
    exact filterEqMvPolynomial z'.A.subtype w _
  have hR : filterInProof_3 (fun i a => valueImpl (x i) (𝓑.s a)) (onePointZMod_6 z (mvPolynomialCardCarrier P e D)) =
      MvPolynomial.map z'.φ
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map matrixInProof_953 H₀)) := by
    rw [← filterEqMvPolynomial z'.φ w, MvPolynomial.map_map]
    congr 1
    · funext i a
      rw [← evalIdentity_13]
      exact ((hz'.mem (.inr i) _ (hsx i a)).2).symm
    · ext γ
      rw [coeffIdentity_86, ← memSpanPair, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        RingHom.comp_apply, ← evalIdentity_13]
      exact ((subringIff_31.1 (hle (H₀.coeff γ).2)).2.2).symm
  rw [hL, hR, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨(SetLike.coe_mem _), evalIdentity_13 _ _⟩

end Corollaries.Curves
