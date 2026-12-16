import P.PadicFrobeniusMethod.WeightSupportedMatrices.FractionRingFormallyUnramified
import P.PadicFrobeniusMethod.WeightSupportedMatrices.AlgebIdentityImp
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition
open Matrix MvPowerSeries PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.MvPowerSeriesSliceCondition
open W.ConsInjectiveIffLinearIndependentTheory (mono hzkImpl comapEqValuation aevalIff)

theorem toPIdentity (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, TrdegGeneralTypeCondition B (M i j)) → (∀ i j, TrdegGeneralTypeCondition B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, TrdegGeneralTypeCondition (K * B) (x i) := by
  obtain ⟨K, h⟩ := proj ρ (Option α) β
  set r := Fintype.card (Option α)
  refine ⟨r * (K + r), fun B M M' x B1Impl a b c i => ?_⟩
  obtain ⟨L, l1, l2Impl⟩ := h B M M' B1Impl a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := comapEqValuation (j := none) (hzkImpl _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((l2Impl _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine hsCard ⟨_, v0, v2 none, (c v).1 ((l2Impl v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have tendstoGtAtTop : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left B1Impl (mul_nonneg tendstoGtAtTop tendstoGtAtTop)]

section
variable {A : Type} [CommRing A]
theorem powMembership_81 (D : KillKillData A) {I : Ideal A} (k : ℕ) {f : A} (h : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [comapIdentity_11]
    exact add_mem (powMemO_2 ha (ih hb)) (Ideal.mul_mem_right _ _ hb)
theorem sumIdentity_729 {κ : Type} [Fintype κ] (c : κ → A) (d : κ → KillKillData A) : ∃ D : KillKillData A, ∀ f, D f = ∑ j, c j * d j f :=
  ⟨∑ j, c j • d j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := A) (M := A)) (fun j => c j • d j) _) f).trans (Finset.sum_apply _ _ _)⟩
theorem coeffEqZero_24 {σ : Type} [Fintype σ] {k : ℕ} {f : MvPowerSeries σ A} : f ∈ idealMvPowerSeries_5 σ A ^ k ↔ ∀ ν : σ →₀ ℕ, ν.degree < k → coeff ν f = 0 := by
  have := aevalMemSubmodule_3 (σ := σ) (⊥ : Ideal A) k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun ν => ?_)
  by_cases h : ν.degree < k
  · rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot, Ideal.mem_bot, imp_iff_right h]
  · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)]
end

variable (s : submoduleInProof_7) {d : ℕ}
def submoduleInProof_49 (W : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition d ℂ)) (a : MatrixMvPolynomialCondition s.s.N ℂ) (c : Fin d → SubmoduleSystemMatrixCondition d ℂ) : Prop := ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * pderivEqTotalDegree j (W i) ∈ idealMvPowerSeries_5 (Fin d) ℂ ^ 3
theorem algebraMapSubalgebra : TwoFamGenSymData s.H s.μ ℂ := (isUnitAbsLe s).map (algebraMap ℚ ℂ)
variable {s} {Λ : ChevalleyGroups.LtImpl s.l} {q : FlipCondition s.s.N ℂ} {W Z : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition d ℂ)} {a b : MatrixMvPolynomialCondition s.s.N ℂ} {c : Fin d → SubmoduleSystemMatrixCondition d ℂ}
theorem insertGtMul {A B : Type} [CommRing A] [CommRing B] {u : MatrixMvPolynomialCondition s.s.N A} {v : MatrixMvPolynomialCondition s.s.N B} (h : SubmoduleCondition s.H s.μ Λ u)
    (e : ∀ i, u i = 0 → v i = 0) : SubmoduleCondition s.H s.μ Λ v := fun i z => h i (mt (e i) z)
theorem submoduleCondition_28 {A : Type} [CommRing A] {u : MatrixMvPolynomialCondition s.s.N A} (h : SubmoduleCondition s.H s.μ Λ u) : SubmoduleCondition s.H s.μ ⊤ u := fun i z => ⟨(h i z).1, trivial⟩

theorem submoduleIff_61 (hq : Lie.IsUnitCondition s.H.L q) (hW : SubmoduleCondition s.H s.μ ⊤ W) (hZImpl : SubmoduleCondition s.H s.μ ⊤ Z)
    (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * q.map C * ex s.H W)) : submoduleInProof_49 s W a c ↔ submoduleInProof_49 s Z (q *ᵥ a) c := by
  have G : TwoFamGenSymData s.H s.μ (SubmoduleSystemMatrixCondition d ℂ) := (algebraMapSubalgebra s).map C
  have hInlEqBy_3 : SubmoduleCondition s.H s.μ ⊤ (-Z) := insertGtMul hZImpl fun i => neg_eq_zero.2
  have nW : SubmoduleCondition s.H s.μ ⊤ (-W) := insertGtMul hW fun i => neg_eq_zero.2
  obtain ⟨k, hk⟩ : ∃ k, k = ex s.H (-Z) * q.map C * ex s.H W := ⟨_, rfl⟩
  have ackBound_6 : DerivationSubmoduleDiagonalCondition s.H ⊤ k := hk ▸ addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (G.submoduleIsUnitIffIsUnitDet hInlEqBy_3) (aevalIdentity_7 (g := q) (Λ := ⊤) ⟨hq, fun _ _ _ => trivial⟩ C)) (G.submoduleIsUnitIffIsUnitDet hW)
  rw [← hk] at f
  have h1 : ∀ j i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ (pderivEqTotalDegree j ∘ W)) i = pderivEqTotalDegree j (Z i) := fun j i w => by
    have l1 : SubmoduleCondition s.H s.μ ⊤ (pderivEqTotalDegree j ∘ (-Z)) := insertGtMul hInlEqBy_3 fun i e => (congrArg (pderivEqTotalDegree j) e).trans (map_zero _)
    have e : k.map (pderivEqTotalDegree j) = ad s.H.L _ (k *ᵥ (pderivEqTotalDegree j ∘ W) + pderivEqTotalDegree j ∘ (-Z)) * k := by
      rw [L.addIdentity_2, add_mul, ← ackBound_6.1.2, hk, mulEqAdd_6, mulEqAdd_6, cardGtElim G _ hInlEqBy_3 l1, cardGtElim G _ hW (insertGtMul hW fun i e =>
        (congrArg (pderivEqTotalDegree j) e).trans (map_zero _)), show (q.map C).map (pderivEqTotalDegree j) = 0 from Matrix.ext fun _ _ => valueEqZero_137 j _,
        (G.submoduleIsUnitIffIsUnitDet hInlEqBy_3).1.2, G.mulEqComap hInlEqBy_3 l1]
      noncomm_ring
    have := G.mvPolynomialInProof_9 (blockTriangularIff.1 (aIdentityAddMem f (analyticAtGtDet ackBound_6).isRegular (e ▸ show AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (k.map (pderivEqTotalDegree j)) from fun a b h => (congrArg (pderivEqTotalDegree j) (f a b h)).trans (map_zero _)))) i
    refine eq_of_add_neg_eq_zero ((congrArg _ (map_neg (pderivEqTotalDegree j) (Z i)).symm).trans (by_contra fun z => ?_))
    have : 0 ≤ s.H.wt i ⬝ᵥ s.μ := this z
    omega
  have h2 : ∀ {g : FlipCondition _ (SubmoduleSystemMatrixCondition d ℂ)} {v}, AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ g → (∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → v i ∈ idealMvPowerSeries_5 (Fin d) ℂ ^ 3) →
      ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (g *ᵥ v) i ∈ idealMvPowerSeries_5 (Fin d) ℂ ^ 3 := fun f h i w => subsemiringDepMemOfEqOfMemMem _ _ fun j z => h j (by
    have := not_lt.1 (mt (f i j) z)
    have := abs_le.1 (G.w j)
    omega)
  let v := ex s.H (-W) *ᵥ (C ∘ a) - ∑ j, c j • (pderivEqTotalDegree j ∘ W)
  have h3 : ∀ i, v i = (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * pderivEqTotalDegree j (W i) := fun i => by simp [v]
  have h4 : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ v) i = (ex s.H (-Z) *ᵥ (C ∘ (q *ᵥ a))) i - ∑ j, c j * pderivEqTotalDegree j (Z i) := fun i w => by
    have := G.unfoldExpNegEq nW
    rw [neg_neg] at this
    rw [mulVec_sub, mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 _ i w]
    rw [mulVec_mulVec, hk, mul_assoc, this, mul_one, ← mulVec_mulVec, ringHomMapMulVecEq]
  refine ⟨fun h i w => h4 i w ▸ h2 f (fun i w => (h3 i).symm ▸ h i w) i w, fun h i w => ?_⟩
  have := h2 (insertDistinct f (analyticAtGtDet ackBound_6)) (fun i w => (h4 i w).symm ▸ h i w) i w
  rwa [mulVec_mulVec, nonsing_inv_mul _ (analyticAtGtDet ackBound_6), one_mulVec, h3] at this

section
variable (hd : matrixIdentity_10 s Λ = d) (hZImpl : SubmoduleCondition s.H s.μ Λ Z)
  (inj : Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec)
include hd hZImpl inj

theorem aevalEqSpan {v : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition d ℂ)} (h : SubmoduleCondition s.H s.μ Λ v) : ∃ c : Fin d → SubmoduleSystemMatrixCondition d ℂ, ∀ i, v i = ∑ j, c j * pderivEqTotalDegree j (Z i) := by
  have e := (Finite.equivFinOfCardEq hd).symm
  have sj : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ → ∃ a, (e a).1 = i := fun i w =>
    (e.surjective ⟨i, w⟩).imp fun _ => congrArg Subtype.val
  have z : ∀ i, ¬ (s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ) → Z i = 0 := fun i h => by_contra fun y => h (hZImpl i y)
  have u : IsUnit (of fun a j => pderivEqTotalDegree j (Z (e a).1)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      show constantCoeff.mapMatrix (of fun a j => pderivEqTotalDegree j (Z (e a).1)) = of fun a j => coeff (Finsupp.single j 1) (Z (e a).1) from
        Matrix.ext fun a j => show constantCoeff (pderiv j (Z (e a).1)) = _ by simpa using coeff_pderiv (i := j) (Z (e a).1) 0]
    refine fun x y l => inj (funext fun i => ?_)
    by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
    · obtain ⟨a, rfl⟩ := sj i w
      exact congrFun l a
    · simp [mulVec, dotProduct, z i w]
  obtain ⟨c, hc⟩ : ∃ c, (of fun a j => pderivEqTotalDegree j (Z (e a).1)) *ᵥ c = fun a => v (e a).1 :=
    ⟨(of fun a j => pderivEqTotalDegree j (Z (e a).1))⁻¹ *ᵥ fun a => v (e a).1, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨c, fun i => ?_⟩
  by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
  · obtain ⟨a, rfl⟩ := sj i w
    rw [← show _ = v (e a).1 from congrFun hc a]
    simp only [mulVec, dotProduct, of_apply, mul_comm]
  · simp only [z i w, show v i = 0 from by_contra fun y => w (h i y), map_zero, mul_zero, Finset.sum_const_zero]

theorem evalEqZero_6 (SubalgebraAddBoundMatrixIdentityData : ∀ i, constantCoeff (Z i) = 0) {i} (h : (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ idealMvPowerSeries_5 (Fin d) ℂ ^ 3) {Y : MatrixMvPolynomialCondition s.s.N ℂ}
    (hY : SubmoduleCondition s.H s.μ Λ Y) : (ex s.H Y *ᵥ b) i = 0 := by
  have G : TwoFamGenSymData s.H s.μ (SubmoduleSystemMatrixCondition d ℂ) := (algebraMapSubalgebra s).map C
  have naturalInProof_2 : SubmoduleCondition s.H s.μ Λ (C ∘ Y : MatrixMvPolynomialCondition _ (SubmoduleSystemMatrixCondition d ℂ)) := insertGtMul hY fun i e => (congrArg C e).trans (map_zero _)
  obtain ⟨c, hc⟩ := aevalEqSpan hd hZImpl inj (v := -(C ∘ Y)) (insertGtMul naturalInProof_2 fun i => neg_eq_zero.2)
  obtain ⟨D, hD⟩ := sumIdentity_729 c pderivEqTotalDegree
  have e : D ∘ (-Z) = C ∘ Y := funext fun i => (map_neg D _).trans (by rw [hD, ← hc]; exact neg_neg _)
  have st : ∀ b : MatrixMvPolynomialCondition _ ℂ, D ((ex s.H (-Z) *ᵥ (C ∘ b)) i) = (ex s.H (-Z) *ᵥ (C ∘ (ad s.H.L ℂ Y *ᵥ b))) i := fun b => by
    have := congrFun (hasDerivAtGt D (ex s.H (-Z)) (C ∘ b)) i
    rwa [cardGtElim G D (Z := -Z) (insertGtMul hZImpl fun i => neg_eq_zero.2) (e ▸ naturalInProof_2), e, show D ∘ C ∘ b = 0 from funext fun j => by simp [hD, valueEqZero_137],
      mulVec_zero, add_zero, ← mulVec_mulVec, algebraMapIdentity_2, ringHomMapMulVecEq] at this
  have c0 : ∀ (b : MatrixMvPolynomialCondition _ ℂ) k, (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ idealMvPowerSeries_5 (Fin d) ℂ ^ (k + 1) → b i = 0 := fun b k h => by
    have := congrFun (ringHomMapMulVecEq constantCoeff (ex s.H (-Z)) (C ∘ b)) i
    rw [G.expIdentity_6, show constantCoeff ∘ (-Z) = 0 from funext fun j => by simp [SubalgebraAddBoundMatrixIdentityData],
      show ex s.H (0 : MatrixMvPolynomialCondition _ ℂ) = 1 by simp [ex, L.valueEqZero], one_mulVec] at this
    exact (constantCoeff_C _).symm.trans (this.trans (coeffEqZero_24.1 h 0 (by simp)))
  have h1 := powMembership_81 D _ h
  rw [st] at h1
  have h2 := powMembership_81 D _ h1
  rw [st] at h2
  simp only [ex, sq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply, c0 _ _ h, c0 _ _ h1,
    c0 _ 0 h2, smul_zero, add_zero]

theorem matrixMembership_21 (SubalgebraAddBoundMatrixIdentityData : ∀ i, constantCoeff (Z i) = 0) : Tn s Λ b ↔ ∃ c, submoduleInProof_49 s Z b c := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h⟩ Y hY i w => not_imp_comm.1 fun z => evalEqZero_6 hd hZImpl inj SubalgebraAddBoundMatrixIdentityData ?_ (insertGtMul hY fun i => neg_eq_zero.2)⟩
  · refine (aevalEqSpan hd hZImpl inj (v := fun i => if s.H.wt i ⬝ᵥ s.μ = -1 then (ex s.H (-Z) *ᵥ (C ∘ b)) i else 0) fun i z => ?_).imp
      fun c hc i w => by rw [← hc, if_pos w, sub_self]; exact zero_mem _
    obtain ⟨w, z⟩ := ite_ne_right_iff.1 z
    refine ⟨w, by_contra fun y => z ?_⟩
    let U : MatrixMvPolynomialCondition s.s.N (MvPolynomial (Fin s.s.N) ℂ) := fun a => if s.H.wt a ⬝ᵥ s.μ = -1 ∧ s.H.wt a ∈ Λ then .X a else 0
    have ev : ∀ {T : Type} [CommRing T] (τ : MvPolynomial (Fin s.s.N) ℂ →+* T), τ ((ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i) =
        (ex s.H (-(τ ∘ U)) *ᵥ (τ ∘ MvPolynomial.C ∘ b)) i := fun τ => by
      have := congrFun (ringHomMapMulVecEq τ (ex s.H (-U)) (MvPolynomial.C ∘ b)) i
      rw [((algebraMapSubalgebra s).map MvPolynomial.C).expIdentity_6, show τ ∘ (-U) = -(τ ∘ U) from funext fun j => map_neg τ _] at this
      exact this.symm
    have P0 : (ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i = 0 := MvPolynomial.funext fun x => by
      rw [ev, map_zero, show MvPolynomial.eval x ∘ MvPolynomial.C ∘ b = b from funext fun j => MvPolynomial.eval_C _]
      exact by_contra fun z => y (h _ (fun a e => by_contra fun n => e (by simp [U, n])) i w z)
    have := ev (MvPolynomial.eval₂Hom C Z)
    rw [P0, map_zero, show MvPolynomial.eval₂Hom C Z ∘ MvPolynomial.C ∘ b = C ∘ b from funext fun j =>
      MvPolynomial.eval₂Hom_C _ _ _, show MvPolynomial.eval₂Hom C Z ∘ U = Z from funext fun a => by
        simp only [U, Function.comp_apply]
        split_ifs with n
        · exact MvPolynomial.eval₂Hom_X' _ _ _
        · exact (map_zero _).trans (by_contra fun e => n (hZImpl a (Ne.symm e)))] at this
    exact this.symm
  · simpa [show Z i = 0 from by_contra fun y => z (hZImpl i y).2] using h i w
end

variable (d) in
abbrev matrixInProof_16 := {ν : Fin d →₀ ℕ // ν.degree < 3}
instance : Fintype (matrixInProof_16 d) := (Finsupp.finite_of_degree_lt 3).fintype
variable (s d) in
abbrev SubmoduleSpanCondition_3 := {i // s.H.wt i ⬝ᵥ s.μ = -1} × matrixInProof_16 d
variable (W) in
def M₁ : Matrix (SubmoduleSpanCondition_3 s d) (Fin s.s.N) ℂ := of fun z a => coeff z.2.1 (ex s.H (-W) z.1.1 a)
variable (W) in
def M₂ : Matrix (SubmoduleSpanCondition_3 s d) (Fin d × matrixInProof_16 d) ℂ := of fun z y => coeff z.2.1 (monomial y.2.1 1 * pderivEqTotalDegree y.1 (W z.1.1))
def evalIdentity_12 (c : Fin d × matrixInProof_16 d → ℂ) (j : Fin d) : SubmoduleSystemMatrixCondition d ℂ := ∑ ν : matrixInProof_16 d, C (c (j, ν)) * monomial ν.1 1
theorem submoduleIff_43 {c} : submoduleInProof_49 s W a (evalIdentity_12 c) ↔ M₁ W *ᵥ a = M₂ W *ᵥ c := by
  simp only [submoduleInProof_49, coeffEqZero_24, funext_iff, Prod.forall, Subtype.forall, map_sub, sub_eq_zero, M₁, M₂, evalIdentity_12, mulVec, dotProduct, of_apply,
    map_sum, Function.comp_apply, coeff_mul_C, Finset.sum_mul, mul_assoc, coeff_C_mul, Fintype.sum_prod_type, mul_comm (c _)]
theorem existsSubmoduleEvalIdentity (c : Fin d → SubmoduleSystemMatrixCondition d ℂ) : ∃ c', ∀ (W : MatrixMvPolynomialCondition s.s.N _) a, submoduleInProof_49 s W a c → submoduleInProof_49 s W a (evalIdentity_12 c') := by
  refine ⟨fun y => coeff y.2.1 (c y.1), fun W a h i w => ?_⟩
  have := add_mem (h i w) (sum_mem (t := Finset.univ) fun j _ => Ideal.mul_mem_right (pderivEqTotalDegree j (W i)) _
    (show c j - evalIdentity_12 (fun y => coeff y.2.1 (c y.1)) j ∈ _ from coeffEqZero_24.2 fun ν e => by
      rw [map_sub, evalIdentity_12, map_sum, Finset.sum_eq_single ⟨ν, e⟩ (fun ν' _ n => by
        rw [coeff_C_mul, coeff_monomial_ne fun e => n (Subtype.ext e.symm), mul_zero]) (by simp), coeff_C_mul,
        coeff_monomial_same, mul_one, sub_self]))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] using this

variable (s d) in
theorem small : ∃ c : ℕ, ∀ (X : ℝ) (W : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition d ℂ)), 2 ≤ X → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition X ((W i).coeff ν)) →
    (∀ i j, TrdegGeneralTypeCondition (X ^ c) (M₁ W i j)) ∧ ∀ i j, TrdegGeneralTypeCondition (X ^ c) (M₂ W i j) := by
  let ι := {z : ℝ × MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition d ℂ) // 2 ≤ z.1 ∧ ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition z.1 ((z.2 i).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  have a : transLeExpLeExpLe (subringMvPowerSeries_5 (Fin d) (subringInProof_4 hX) (3 + 1)) fun i => i.1.2 := fun a ν e =>
    ⟨1, fun i => by rw [pow_one]; exact i.2.2 a ν (Nat.le_of_lt_succ e)⟩
  have b := transLeExpLeExpLe.ad (H := s.H) (v := fun i : ι => -i.1.2) fun x => neg_mem (aMembership_19 (Nat.le_succ 3) (a x))
  have e : aInProof_2 (subringMvPowerSeries_5 (Fin d) (subringInProof_4 hX) 3) fun i => ex s.H (-i.1.2) := fun x y => by
    simp only [ex, sq]
    exact add_mem (add_mem (oneApplyExactsGt x y) (b x y)) (mul_mem (bMemSubring hX (b := fun _ => Ring.inverse 2) (ofNat_mem _ 2)
      (funext fun _ => (mul_comm _ _).trans ((algebraMapSubalgebra s).map C).starIdentity)) (b.mul b x y))
  obtain ⟨c, hc⟩ := valuationIdentity_2 hX (fun (z : SubmoduleSpanCondition_3 s d × (Fin s.s.N ⊕ Fin d × matrixInProof_16 d)) i => z.2.elim (M₁ i.1.2 z.1) (M₂ i.1.2 z.1)) (by
    rintro ⟨z, y | y⟩
    · exact e _ _ _ z.2.2
    · exact mul_mem (monomialMembership_5 y.2.1 (one_mem _)) (pderivMembership y.1 (a z.1.1)) _ z.2.2)
  exact ⟨c, fun X W h h' => ⟨fun i j => hc (i, .inl j) ⟨(X, W), h, h'⟩, fun i j => hc (i, .inr j) ⟨(X, W), h, h'⟩⟩⟩

theorem valuationIdentityForAllData : SubmoduleMvPowerSeriesCondition := fun s hs => by
  choose c hc using small s
  choose K hK using fun d => proj (SubmoduleSpanCondition_3 s d) (Fin s.s.N) (Fin d × matrixInProof_16 d)
  choose K' hK' using fun d => toPIdentity (SubmoduleSpanCondition_3 s d ⊕ SubmoduleSpanCondition_3 s d) (Fin s.s.N) (Fin d × matrixInProof_16 d)
  obtain ⟨n, hn⟩ := Finite.exists_le fun d : Fin (s.s.N + 1) => c d + K d + K' d
  refine ⟨n, fun X Λ q W Z logLeSubmodule hq hW hZImpl h0 inj f hW' => ?_⟩
  have n1 : c (matrixIdentity_10 s Λ) + K (matrixIdentity_10 s Λ) + K' (matrixIdentity_10 s Λ) ≤ n :=
    hn ⟨matrixIdentity_10 s Λ, Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)⟩
  have injectiveNeSubmatrix : 1 ≤ X := by linarith
  have valuationLePow : ∀ k : ℕ, c (matrixIdentity_10 s Λ) + k ≤ n → k * X ^ c (matrixIdentity_10 s Λ) ≤ X ^ n := fun k h => by
    linarith [finrankEqSubmodule logLeSubmodule k (c (matrixIdentity_10 s Λ)), pow_le_pow_right₀ injectiveNeSubmatrix h]
  have t1 := fun a c => submoduleIff_61 (a := a) (c := c) hq hW (submoduleCondition_28 hZImpl) f
  have t2 := fun b => matrixMembership_21 (b := b) rfl hZImpl inj fun i => (h0 i).2
  obtain ⟨w1Impl, w2Impl⟩ := hc _ X W logLeSubmodule hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, l2Impl⟩ := hK _ _ _ _ (one_le_pow₀ injectiveNeSubmatrix) w1Impl w2Impl
    refine ⟨L, fun i j => oneNeZeroMono (mono (l1 i j) (valuationLePow _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← l2Impl, ← submoduleIff_43, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (existsSubmoduleEvalIdentity c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨z1Impl, z2Impl⟩ := hc _ X Z logLeSubmodule hZ'
  have q0 : TrdegGeneralTypeCondition (X ^ c (matrixIdentity_10 s Λ)) 0 := oneNeZeroMono aevalIff (by positivity)
  refine hsCard (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ injectiveNeSubmatrix) ?_ ?_ (fun u => ?_) i) (valuationLePow _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [w1Impl _ _, q0, q0, z1Impl _ _]
  · rintro (r | r) a
    exacts [w2Impl _ _, z2Impl _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← submoduleIff_43]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => evalEqZero_6 rfl hZImpl inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (existsSubmoduleEvalIdentity c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition
