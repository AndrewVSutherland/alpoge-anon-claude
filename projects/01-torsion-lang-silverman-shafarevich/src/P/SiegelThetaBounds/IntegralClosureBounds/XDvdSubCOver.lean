import P.SiegelThetaBounds.ThetaCharacteristics.Clear

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev matrixInProof_43 (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def mvPolynomialInProof_87 {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem mvPolynomialIdentity_57 {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : mvPolynomialInProof_87 T f = MvPolynomial.aeval T f := rfl
theorem mvPolynomialMemA {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : mvPolynomialInProof_87 x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem mvPolynomialInProof_379 {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 y) (mvPolynomialInProof_87 y') := by
  refine subfieldClosure_3 (algebraicIndependent_iff_injective_aeval.1 h) (mvPolynomialMemA _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [intermediateFieldSubsetAdjoinMem y i, inv_mem (intermediateFieldSubsetAdjoinMem y i)]
  · have : y' i ∈ Subfield.closure (Set.range (mvPolynomialInProof_87 y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem isUnitMvPolynomial_2 {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure subringMvPolynomial_4 (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ submoduleMatrix_5 (matrixInProof_43 T), c ≠ 0 → O.valuation c = 1

theorem subringMvPolynomial_4.zModIff (h : subringMvPolynomial_4 T O) {c : L} (hc : c ∈ submoduleMatrix_5 (matrixInProof_43 T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem subringMvPolynomial_4.eq (h : subringMvPolynomial_4 T O) {a c c' : L} (hc : c ∈ submoduleMatrix_5 (matrixInProof_43 T)) (hc' : c' ∈ submoduleMatrix_5 (matrixInProof_43 T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem submoduleMatrixBound (T : Fin (n + 1) → L) : submoduleMatrix_5 (matrixInProof_43 T) ≤ submoduleMatrix_5 T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def mvPolynomialInProof (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem mvPolynomialEqZero_82 : mvPolynomialInProof n (MvPolynomial.X 0) = 0 := by simp [mvPolynomialInProof]
theorem mvPolynomialIdentity_564 (i : Fin n) : mvPolynomialInProof n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [mvPolynomialInProof]
theorem mvPolynomialDivisibility_5 (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (mvPolynomialInProof n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mvPolynomialEqZero_82]
    · rw [map_mul, mvPolynomialIdentity_564, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem mvPolynomialEqF_6 (F : MvPolynomial (Fin n) ℤ) : mvPolynomialInProof n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, mvPolynomialIdentity_564]
theorem mvPolynomialNeZero_15 {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : mvPolynomialInProof n J ≠ 0 := fun e =>
  h (by simpa [e] using mvPolynomialDivisibility_5 J)
theorem matrixEqMvPolynomial_6 (F : MvPolynomial (Fin n) ℤ) : mvPolynomialInProof_8 (matrixInProof_43 T) F = mvPolynomialInProof_8 T (MvPolynomial.rename Fin.succ F) := by
  rw [aevalIdentity_32, aevalIdentity_32, MvPolynomial.aeval_rename]; rfl
theorem algebraicIndependentMatrix (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (matrixInProof_43 T) := h.comp _ (Fin.succ_injective n)

theorem Over.residueIdentity (h : AlgebraicIndependent ℚ T) (hO : Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O) : subringMvPolynomial_4 T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (mvPolynomialInProof_8 (matrixInProof_43 T) F) = 1 := fun F hF => by
    rw [matrixEqMvPolynomial_6]
    refine hO.mvPolynomialIdentity fun d => hF ?_
    have := map_dvd (mvPolynomialInProof n) d
    rwa [mvPolynomialEqZero_82, mvPolynomialEqF_6, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (valuationInProof_10 h hO).lt, fun c hc h0 => ?_⟩
  have hF := subfieldClosureSubfield (algebraicIndependentMatrix h)
  obtain ⟨x, y, hy, e⟩ := hF.mvPolynomialEqEval ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.evalIffFilter hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.isLocalRingIffValuation (hO : Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (mvPolynomialInProof_8 T J - mvPolynomialInProof_8 (matrixInProof_43 T) (mvPolynomialInProof n J)) < 1 := by
  rw [matrixEqMvPolynomial_6, ← map_sub]; exact (hO _).2.2 (mvPolynomialDivisibility_5 J)

abbrev evalRingHomInProof (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem sIdentity_44 : evalRingHomInProof j s X = s := eval₂_X _ _
theorem evalSubringClassEq (x : P) : evalRingHomInProof j s (C x) = j x := eval₂_C _ _
theorem aMembership_56 {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    evalRingHomInProof j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem ArithmeticSubmoduleMatrixCondition.k (hκ : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 (matrixInProof_43 T)) j) (x : P) : j x ∈ submoduleMatrix_5 (matrixInProof_43 T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem subringMvPolynomial_4.over (h : subringMvPolynomial_4 T O) (hκ : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 (matrixInProof_43 T)) j) (hs : O.valuation s < 1) : Over (evalRingHomInProof j s) X O := by
  have m := aMembership_56 O (fun x => h.zModIff (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (evalRingHomInProof j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, sIdentity_44]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, evalSubringClassEq] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem subringMvPolynomial_4.mvPolynomialEqEval (h : subringMvPolynomial_4 T O) (hκ : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 (matrixInProof_43 T)) j) (hs : O.valuation s < 1) (hK : s ∈ submoduleMatrix_5 T) {c : P}
    (hc : T 0 = j c * s) : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 T) (evalRingHomInProof j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, evalRingHomInProof j s x ∈ Subfield.closure (Set.range (evalRingHomInProof j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine subfieldClosure_3 ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (aMembership_56 _ (fun x => submoduleMatrixBound T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, sIdentity_44] at hx
    have := (h.over hκ hs).mvPolynomialIdentity ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, evalSubringClassEq, sIdentity_44, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.mvPolynomialEqEval ⟨_, intermediateFieldSubsetAdjoinMem (matrixInProof_43 T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [evalSubringClassEq, evalSubringClassEq, ← e, mul_div_cancel_right₀ _ (hκ.evalIffFilter hy)] at this

theorem subringMvPolynomial_4.valuationLtOne_95 (h : subringMvPolynomial_4 T O) (hκ : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 (matrixInProof_43 T)) j) (b : submoduleMatrix_5 T) (hb : (b : L) ∈ O) :
    ∃ c ∈ submoduleMatrix_5 (matrixInProof_43 T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.mvPolynomialEqEval hκ h.lt (intermediateFieldSubsetAdjoinMem T 0) (c := 1) (by simp)).polynomialIdentity b
  have y0Impl : j (y.coeff 0) ≠ 0 := hκ.evalIffFilter fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, evalSubringClassEq] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (evalRingHomInProof j (T 0) x - j (x.coeff 0) - b * (evalRingHomInProof j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) y0Impl, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem isLocalRingIffValuation_3 (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem subringMvPolynomial_4.cIdentity_23 (h : subringMvPolynomial_4 T O) (hκ : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 (matrixInProof_43 T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (evalRingHomInProof j s).IsIntegralElem b) (hc : c ∈ submoduleMatrix_5 (matrixInProof_43 T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have subInProof_39 : b ∈ O := (isIntegralIffPolynomial _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (evalRingHomInProof j s).codRestrict O fun x => (hO x).1
  let ι : submoduleMatrix_5 (matrixInProof_43 T) →+* O := (algebraMap (submoduleMatrix_5 (matrixInProof_43 T)) L).codRestrict O fun x => h.zModIff x.2
  let matrixIdentityEqToP : P →+* submoduleMatrix_5 (matrixInProof_43 T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (matrixIdentityEqToP.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (matrixIdentityEqToP (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, isLocalRingIffValuation_3]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, evalSubringClassEq] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, subInProof_39⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, subInProof_39⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, isLocalRingIffValuation_3]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, subInProof_39⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.algebraMapIdentity_33 (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (matrixIdentityEqToP.comp constantCoeff) (algebraMap (submoduleMatrix_5 (matrixInProof_43 T)) L) _).symm.trans (by rw [h4, map_zero])

theorem subringMvPolynomial_4.matrixEqFinitePlace (ext : PtsMatrixCondition) (h : subringMvPolynomial_4 T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : HsImpl T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - mvPolynomialInProof_8 (matrixInProof_43 T) F) < 1) : submoduleInProof_10 F D B := by
  intro t r h1 h2
  have hκ := mvPolynomialInProof_379 (y := matrixInProof_43 T) (algebraicIndependentMatrix hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ subringInProof_12 T, (evalRingHomInProof (mvPolynomialInProof_87 (matrixInProof_43 T)) (T 0)).IsIntegralElem b := fun b hb => (isIntegralIffPolynomial _).2 fun V hV =>
    aMemO_2.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : subringInProof_12 T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((subringInProof_12 T).subtype.codRestrict O fun b => (isIntegralIffPolynomial _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : subringInProof_12 T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (isLocalRingIffValuation_3 _)
  let matrixSubmodule_3 : (MvPolynomial (Fin n) ℚ)[X] →+* subringInProof_12 T := (evalRingHomInProof (mvPolynomialInProof_87 (matrixInProof_43 T)) (T 0)).codRestrict _
    (aMembership_56 _ (mvPolynomialMemA _ (fun i => aMembershipSubringMembershipMem T _) (subringMembership_4 T)) (aMembershipSubringMembershipMem T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp matrixSubmodule_3) ((mvPolynomialInProof_87 t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q matrixSubmodule_3 (subringInProof_12 T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (matrixSubmodule_3 x)).1 hx))
        change mvPolynomialInProof_87 t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (evalRingHomInProof (mvPolynomialInProof_87 (matrixInProof_43 T)) (T 0) x) = mvPolynomialInProof_87 t (x.coeff 0) := fun x =>
    (evalIdentity_13 _ (matrixSubmodule_3 x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (matrixInProof_43 T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : mvPolynomialInProof_8 (matrixInProof_43 T) F ∈ subringInProof_12 T := aevalMemAdjoin _ (fun i => aMembershipSubringMembershipMem T _) F
  have e := valuationBound_11 (ψ.comp ρ.rangeRestrict) ha.aMembership m
  rw [valInProof _ (sub_mem ha.aMembership m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, aevalIdentity_32,
    mvPolynomialIdentity_3 _ fun i => aMembershipSubringMembershipMem T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem valueEqZero_501 (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem valueEqZero_468 (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ submoduleMatrix_5 (matrixInProof_43 T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact valueEqZero_501 δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem derivativeIdentity_10 (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (evalRingHomInProof j s x) = evalRingHomInProof j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, sIdentity_44, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (submoduleMatrix_5 T) L]

theorem aMemComap {V : ValuationSubring L} (g : L ≃ₐ[submoduleMatrix_5 T] L) {a : L} (ha : a ∈ submoduleMatrix_5 T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem subringMvPolynomial_4.valuationEqOne_2 (h : subringMvPolynomial_4 T O) (hκ : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 (matrixInProof_43 T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ submoduleMatrix_5 T) (hw₀ : w₀ ∈ submoduleMatrix_5 (matrixInProof_43 T))
    (finsuppStrictBound : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → DDImpl δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (g (DDImpl δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[submoduleMatrix_5 T] L) (hc : c ∈ submoduleMatrix_5 (matrixInProof_43 T))
    (l : O.valuation (∑ i ∈ B, g i (DDImpl δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, hJImpl⟩ := (h.mvPolynomialEqEval hκ h.lt (intermediateFieldSubsetAdjoinMem T 0) (c := 1) (by simp)).algebraMapIdentity_33 (b := ⟨w, hw⟩)
    ((isIntegralIffPolynomial _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at hJImpl
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, evalSubringClassEq, hJImpl] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ finsuppStrictBound
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have submoduleMatrix_6 : s ∈ submoduleMatrix_5 T := by
    have := div_mem (intermediateFieldSubsetAdjoinMem T 0) (submoduleMatrixBound T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ finsuppStrictBound] at this
  have sumLeIsNonarchimedean : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have morSubalgebraEndGt : δ s = s := by
    rw [hs, δ.leibniz, valueEqZero_468 δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ finsuppStrictBound d0
  have leCiSupBddAboveRangeLe := sumLeIsNonarchimedean.trans_lt h.lt
  have hF := h.mvPolynomialEqEval hκ leCiSupBddAboveRangeLe submoduleMatrix_6 (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ leCiSupBddAboveRangeLe
  have disjointCen := derivativeIdentity_10 δ (fun x => valueEqZero_468 δ d1 (hκ.k x)) morSubalgebraEndGt
  have hK := hF.aevalEqPolynomial δ fun x => ⟨_, disjointCen x⟩
  have z1Impl : evalRingHomInProof j s (C c₀ * X) = T 0 := by rw [map_mul, evalSubringClassEq, sIdentity_44, e0, hs]
  set mvPolynomialWittVector_2 : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have vAddRingChar : w = w₀ * evalRingHomInProof j s mvPolynomialWittVector_2 := by
    have : evalRingHomInProof j s (J.divX.comp (C c₀ * X)) = evalRingHomInProof j (T 0) J.divX := by rw [← z1Impl]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, sIdentity_44, ← hJImpl]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, sIdentity_44, evalSubringClassEq, e0]
    linear_combination evalRingHomInProof j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have hCoeffDistinct_12 : mvPolynomialWittVector_2 ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have zMemO_2 : ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, g (DDImpl δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, sumLeIsNonarchimedean]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (DDImpl δ Λ f) / s ^ k) hCoeffDistinct_12 fun π hπ submoduleExpIdentity_5 => by
    suffices ∃ V, Over (evalRingHomInProof j s) π V ∧ ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, g (DDImpl δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, submoduleMatrix_6⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.elimInProof prime_X hπ dX, zMemO_2⟩
    obtain ⟨V, hV⟩ := subringCarrier _ L (evalRingHomInProof j s) π hF.inj hπ
    refine ⟨V, hV, fun g => rMemOnePoint (w := s ^ k) (by
      have := hV.mvPolynomialIdentity dX
      rw [sIdentity_44] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => aMemComap g (submoduleMatrixBound T (hκ.k x)) (by simpa using (hV (C x)).1)
    have prodEqMul : T 0 ∈ V.comap (g : L →+* L) := aMemComap g (intermediateFieldSubsetAdjoinMem T 0) (z1Impl ▸ (hV _).1)
    by_cases modularFormDiscriminant_2 : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => finsuppStrictBound (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd modularFormDiscriminant_2 (C_ne_zero.2 c0)
      have ld := (hV.metricStrictBound hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).valuationLtOne_5 δ
        (hV.valuationBound_8 hF hπ δ (fun x => disjointCen x ▸ (hV _).1) (by rw [disjointCen, derivative_of_natDegree_zero hd]; simp))
      rw [← inductionOnEmptyEq δ g (minpolyIdentityMinpolyEq δ hK g), ← V.valuation_le_one_iff]
      exact (mapSubLeMulBoundLe δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 prodEqMul)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 prodEqMul (aMemComap g (inv_mem (mul_mem (intermediateFieldSubsetAdjoinMem T 0) hw)) ?_))
      have u1 := hV.mvPolynomialIdentity modularFormDiscriminant_2
      have primrecGtUnpair := hV.mvPolynomialIdentity dX
      rw [evalSubringClassEq, e0] at u1; rw [sIdentity_44] at primrecGtUnpair
      rw [← V.valuation_le_one_iff, map_inv₀, vAddRingChar, hs, map_mul, map_mul, map_mul, u1, primrecGtUnpair, hV.mvPolynomialIdentity submoduleExpIdentity_5]; simp
  refine h.cIdentity_23 hκ leCiSupBddAboveRangeLe hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have subInProof_48 : ∑ i ∈ B, g i (DDImpl δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => zMemO_2 _
  have singleIdentity : ∑ i ∈ B, g i (DDImpl δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (DDImpl δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ mvPolynomialWittVector_2 - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one mvPolynomialWittVector_2 m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (DDImpl δ Λ f) / s ^ k
  have e : evalRingHomInProof j s mvPolynomialWittVector_2 ^ m * a - w₀ ^ k * c = (evalRingHomInProof j s mvPolynomialWittVector_2 ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (DDImpl δ Λ f) / T 0 ^ k - c) := by
    linear_combination singleIdentity
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 subInProof_48)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end SiegelModularVarieties.IntegralClosureBounds
