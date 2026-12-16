import P.SiegelSubdomainBounds.SiegelReductionTheory.PowNormalizer
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.MixedShimuraVarieties.MixedLieSubalgebras.LinearCombinationSingleLinearCombination
import P.MixedShimuraVarieties.MixedSiegelBounds.MvPolynomialGt
set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MixedSiegelBounds
open SiegelModularVarieties OptimalSubvarieties NumberField
open SiegelOptimalBounds (ContainsSpecialLinearImpl E rBound)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast matrixInProof_2 rtImpl)
def ValuationConditionSubCondition_2 : Prop := ∀ g M c 𝒯, OptimalSubvarieties.ValuationCondition g M c 𝒯 → ∀ (r : ℕ) (𝔲 : OptimalSubvarieties.Sub r) R, ContainsSpecialLinearImpl R → g ≤ R → r ≤ R → M ≤ R →
  (∀ S ∈ 𝔲, S.IsSymm) → SubmoduleSpanCondition 𝔲 R → ∃ D : distLeAdd g r M 𝔲, D.n ≤ E 4 R ∧ ∀ i, (D.α i).degree ≤ E 4 R
def SubringConditionSubmoduleSubmodule : Prop := SubringCondition_11 6 fun g r M 𝔲 D R => ∀ p ∈ detEqUniv g r, ∃ T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p, matrixInProof_2 M 𝔲 T ∧
  ∀ (k : snocLast) [NumberField k], ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (rtImpl (OptimalSubvarieties.co M T) i)) ∧ (ThetaGaloisOrbits.numberFieldHeight k (rtImpl (OptimalSubvarieties.co M T))).ncard ≤ E 9 R
def SubmoduleSpanCondition_15 : Prop := ∀ (g r : ℕ) (𝔲 : OptimalSubvarieties.Sub r) R, SubmoduleSpanCondition 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, LowLieCondition A) → TotalDegreeCondition 𝔩 N →
  TotalDegreeCondition (detNeAlgebraMap g 𝔲 ⊔ 𝔩) (N + R)
theorem repEqTop.factorialBound {k g r M R : ℕ} (l : subringInProof k g M) (h : repEqTop g r M R) : ContainsSpecialLinearImpl R ∧ g ≤ R ∧ r ≤ R ∧ M ≤ R :=
  ⟨(l.arithmeticAllDegreesForm_3.E 95).mono h.1, by have := h.2; omega, by have := h.2; omega, (rBound 95 M).trans h.1⟩
end MixedSiegelBounds

namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties
open SiegelOptimalBounds (E ContainsSpecialLinearImpl Le)
variable {g r : ℕ}
theorem oneMulVecSubmodule {𝔩 : Lie (g + r)} {N : ℕ} (h : SubmoduleSpanCondition 𝔩.toSubmodule N) : TotalDegreeCondition 𝔩 N :=
  ⟨1, fun _ => one_mulVec _, h.trans (Submodule.span_mono fun A ⟨a, B, b, e⟩ => ⟨a, B, b, by
    rw [_root_.inv_one, show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mul, Matrix.mul_one]; exact e⟩)⟩
theorem toSubmoduleInProof_9 (m1 : SubringSubalgebraCondition) {𝔲 : Sub r} {X : ℕ} (h : SubmoduleSpanCondition 𝔲 X) : SubmoduleSpanCondition (detNeAlgebraMap g 𝔲).toSubmodule X := fun A hA => by
  obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  refine push (s := {A ∈ (detNeAlgebraMap g 𝔲).toSubmodule | IBImpl X A}) h
    (subringSubalgebra_2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _)
    (fun B b m => ⟨((m1 g r).2.2.1 𝔲 _).2 ⟨_, m, rfl⟩, iffMatrixMono.2 fun i j => ?_⟩) S hS
  change ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = analyticAtIdentity 0 0 0 (aevalIdentity_14 ℚ B) i j
  obtain ⟨x | x | x, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨y | y | y, rfl⟩ := (e3Impl g r).surjective j <;>
    first | (refine ⟨0, by simp, ?_⟩; simp [analyticAtIdentity, detEqFromCols]; done) | exact ⟨B x y, b x y, by simp [analyticAtIdentity, detEqFromCols]⟩
theorem aMemH {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)}
    {N : ℕ} (h : SubmoduleSpanCondition U N) (H : AddSubgroup (Matrix m n ℤ)) (hH : ∀ z, aevalIdentity_14 ℚ z ∈ U →
      (∀ i j, |z i j| ≤ (2 * (Fintype.card (m × n) * cardFactorial (m × n) N) : ℕ)) → z ∈ H) (a) (ha : aevalIdentity_14 ℚ a ∈ U) : a ∈ H := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i j, |a i j| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : m × n => (a p.1 p.2).natAbs).bddAbove
    exact ⟨B, fun i j => by rw [← Int.natCast_natAbs]; exact_mod_cast hB ⟨(i, j), rfl⟩⟩
  induction B generalizing a with
  | zero => exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 (Nat.zero_le _))
  | succ B ih =>
    by_cases c : B + 1 ≤ 2 * (Fintype.card (m × n) * cardFactorial (m × n) N)
    · exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 c)
    obtain ⟨z, z1Impl, z2Impl⟩ := inlBound h ((submoduleMatrix_6 ℝ U).smul_mem 2⁻¹ (matrixMemSubmoduleMatrix ha))
    generalize Fintype.card (m × n) * cardFactorial (m × n) N = K at c z2Impl
    have k : ∀ i j, |z i j| ≤ B ∧ |(a - z) i j| ≤ B := fun i j => by
      have h1 := abs_le.1 (z2Impl i j)
      rw [show ((2⁻¹ : ℝ) • matrixInProof_4 (aevalIdentity_14 ℚ a)) i j = 2⁻¹ * (a i j : ℝ) by simp [matrixInProof_4]] at h1
      have h2 : a i j - 2 * z i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.2] : (a i j : ℝ) - 2 * z i j ≤ 2 * K)
      have h3 : 2 * z i j - a i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.1] : 2 * (z i j : ℝ) - a i j ≤ 2 * K)
      have h4 := abs_le.1 (hB i j)
      rw [Matrix.sub_apply, abs_le, abs_le]
      omega
    rw [← add_sub_cancel z a]
    exact add_mem (ih z z1Impl fun i j => (k i j).1)
      (ih _ (Set.mem_of_eq_of_mem ((matrixInProof_323 ℚ).map_sub a z) (U.sub_mem ha z1Impl)) fun i j => (k i j).2)
def canonicalHeights_3 (o : Ox r) : subalgebraInProof_3 r ℚ →ₗ[ℚ] ℚ where
  toFun S := inlIdentity o ⬝ᵥ S *ᵥ inlIdentity o
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]
theorem smoothHypersurfacesCanonical (o : Ox r) : SmoothHypersurfacesImpl 1 (canonicalHeights_3 o) := iffMatrixMono.2 fun i j => by
  have e : canonicalHeights_3 o (single i j 1) = inlIdentity o i * inlIdentity o j := by
    change inlIdentity o ⬝ᵥ single i j 1 *ᵥ inlIdentity o = _
    rw [single_mulVec, one_mul]; exact dotProduct_single _ _ _
  have v : ∀ j, inlIdentity o j = 0 ∨ inlIdentity o j = 1 := fun j => by
    rcases o with _ | p
    · exact .inl rfl
    · simp only [inlIdentity, Option.elim_some]; split_ifs <;> simp
  rw [of_apply, e]
  rcases v i with a | a <;> rcases v j with b | b <;> rw [a, b]
  exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
theorem cardLeMul_12 (r : ℕ) : Fintype.card (ThetaGaloisOrbits.PrimrecConstCondition r) ≤ r * r := (Fintype.card_subtype_le _).trans (by simp)
theorem cardLeAdd_21 (r : ℕ) : Fintype.card (Ox r) ≤ r * r + 1 := by
  rw [Fintype.card_option]; exact Nat.add_le_add_right (cardLeMul_12 r) 1
theorem uLeCard {𝔲 : Sub r} {R : ℕ} (hB : ContainsSpecialLinearImpl R) (hr : r ≤ R) (h : SubmoduleSpanCondition 𝔲 R) : ∃ (K : ℕ) (t : Set (Ox r → ℤ)),
    K ≤ E 2 R ∧ (∀ a ∈ t, ∀ o, (a o).natAbs ≤ K) ∧
      ∀ a, a ∈ AddSubgroup.closure t ↔ ∀ v ∈ C.subgroupEquiv 𝔲, ∑ o, (a o : ℚ) * v o = 0 := by
  let lv : (Ox r → ℚ) → Matrix Unit (Ox r) ℚ →ₗ[ℚ] ℚ := fun v => ∑ o, v o • entryLinearMap ℚ ℚ () o
  have e : ∀ v x, lv v x = ∑ o, x () o * v o := fun v x => by
    simp only [lv, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply, smul_eq_mul, mul_comm]
  let U : Submodule ℚ (Matrix Unit (Ox r) ℚ) := ⨅ v ∈ C.subgroupEquiv 𝔲, LinearMap.ker (lv v)
  have hU : ∀ x, x ∈ U ↔ ∀ v ∈ C.subgroupEquiv 𝔲, ∑ o, x () o * v o = 0 := fun x => by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, e]
  have q : MvPolynomialTotalDegreeCondition_2 U (Fintype.card (Fin r × Fin r) * (1 * R) + 1) := ⟨lv '' {v ∈ C.subgroupEquiv 𝔲 | ∀ o, ∃ z : ℤ,
      |z| ≤ (Fintype.card (Fin r × Fin r) * (1 * R) + 1 : ℕ) ∧ (z : ℚ) = v o}, by
      rintro _ ⟨v, hvImpl, rfl⟩
      refine iffMatrixMono.2 fun i o => (hvImpl.2 o).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      rw [of_apply, e]; simp [single], fun x => (hU x).trans ⟨by
      rintro hx _ ⟨v, hvImpl, rfl⟩
      exact (e v x).trans (hx v hvImpl.1), by
      rintro hx _ (rfl | ⟨S, hS, rfl⟩)
      · exact (e _ x).symm.trans (hx _ ⟨1, ⟨.inl rfl, fun o => ⟨1, by rw [abs_one]; omega, Int.cast_one⟩⟩, rfl⟩)
      · have f : ∀ S, (∑ o, x () o • canonicalHeights_3 o) S = ∑ o, x () o * C.isAdicCompleteIdeal S o := fun S => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
        have := push (s := {0}) h (∑ o, x () o • canonicalHeights_3 o) (fun B b m => (f _).trans ((e _ x).symm.trans (hx _
          ⟨_, ⟨.inr ⟨_, m, rfl⟩, fun o => ((smoothHypersurfacesCanonical o).val ⟨B, b, rfl⟩).imp fun z hz =>
            ⟨hz.1.trans (Nat.cast_le.2 (Nat.le_succ _)), hz.2⟩⟩, rfl⟩))) S hS
        rwa [Submodule.span_zero_singleton, Submodule.mem_bot, f] at this⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Fintype.card (Unit × Ox r) * cardFactorial (Unit × Ox r) (cardFactorial (Unit × Ox r)
    (Fintype.card (Fin r × Fin r) * (1 * R) + 1))) := ⟨_, rfl⟩
  refine ⟨K, {a | (∀ v ∈ C.subgroupEquiv 𝔲, ∑ o, (a o : ℚ) * v o = 0) ∧ ∀ o, (a o).natAbs ≤ K}, ?_, fun a h => h.2,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : Fintype.card (Unit × Ox r) ≤ E 1 R := by
      rw [Fintype.card_prod, Fintype.card_unit, one_mul]
      exact (cardLeAdd_21 r).trans (SiegelOptimalBounds.integralBoundEqMin hB (((Le.subInProof_2 hr).mul (Le.subInProof_2 hr)).add Le.ackBound))
    have h2 := (subalgebraInProof_51 hB (Nat.zero_le R) hr le_rfl).2.2.2.1
    rw [hK]
    exact SiegelOptimalBounds.polynomialIdentity_2 hB (Le.mono (Le.mul Le.ackBound (Le.mul (Le.subInProof_2 h1) (((valuationSubringCardFactorial _ _ h1).mono (j := 10)).val
      ((valuationSubringCardFactorial _ _ h1).val (((Le.subInProof_2 h2).mul (Le.mul Le.ackBound (Le.subInProof_2 (SiegelOptimalBounds.rBound 1 R)))).add Le.ackBound))))))
  · exact (hU _).1 ((AddSubgroup.closure_le (U.toAddSubgroup.comap ((matrixInProof_323 ℚ).toAddMonoidHom.comp
      (Pi.constAddMonoidHom Unit (Ox r → ℤ))))).2 (fun a h => (hU _).2 h.1) ha)
  · exact AddSubgroup.mem_closure.2 fun H hH => aMemH (cardFactorial_7 q)
      (H.comap (Pi.evalAddMonoidHom (fun _ : Unit => Ox r → ℤ) ())) (fun z z1Impl z2Impl => hH (a := z ()) ⟨(hU _).1 z1Impl, fun o => by
        have := z2Impl () o
        rw [← hK, ← Int.natCast_natAbs] at this
        exact Nat.cast_le.1 this⟩) (of fun _ => a) ((hU _).2 ha)
theorem idealSpanBound {𝔲 : Sub r} {R : ℕ} (hB : ContainsSpecialLinearImpl R) (hr : r ≤ R) (h : SubmoduleSpanCondition 𝔲 R) {s : Finset (ThetaGaloisOrbits.PrimrecConstCondition r)}
    (hs : Function.Injective fun (S : 𝔲) (m : s) => ThetaGaloisOrbits.idealSpan_2 S.1 m.1) (e : 𝔲) (m : s) (h1 : ThetaGaloisOrbits.idealSpan_2 e.1 m.1 = 1)
    (h0 : ∀ m' : s, m' ≠ m → ThetaGaloisOrbits.idealSpan_2 e.1 m'.1 = 0) (m' : ThetaGaloisOrbits.PrimrecConstCondition r) : (ThetaGaloisOrbits.idealSpan_2 e.1 m').den ≤ E 2 R := by
  let W : Sub r := ⨅ a : {a : s // a ≠ m}, LinearMap.ker (canonicalHeights_3 (some a.1.1))
  have q : MvPolynomialTotalDegreeCondition_2 W 1 := ⟨Set.range fun a : {a : s // a ≠ m} => canonicalHeights_3 (some a.1.1), by rintro _ ⟨a, rfl⟩; exact smoothHypersurfacesCanonical _,
    fun x => by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]⟩
  have sp := cardFactorial_7 ((cardFactorial_8 h).degreeOfLeN q)
  obtain ⟨x, x1, x2Impl, powBoundInProof_2⟩ : ∃ x ∈ 𝔲 ⊓ W, IBImpl (cardFactorial (Fin r × Fin r) (cardFactorial (Fin r × Fin r) R + 1)) x ∧ canonicalHeights_3 (some m.1) x ≠ 0 := by
    by_contra! c
    have := push (s := {0}) sp (canonicalHeights_3 (some m.1)) (fun B b mm => c _ mm ⟨B, b, rfl⟩) e.1
      ⟨e.2, (Submodule.mem_iInf _).2 fun a => h0 a.1 a.2⟩
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨z, z1Impl, z2Impl⟩ := (smoothHypersurfacesCanonical (some m.1)).val x2Impl
  obtain ⟨w, -, w2Impl⟩ := (smoothHypersurfacesCanonical (some m')).val x2Impl
  have ex : (⟨x, x1.1⟩ : 𝔲) = (z : ℚ) • e := hs (funext fun a => by
    change canonicalHeights_3 (some a.1) x = canonicalHeights_3 (some a.1) ((z : ℚ) • e.1)
    rw [map_smul, smul_eq_mul]
    by_cases c : a = m
    · rw [c, ← z2Impl, show canonicalHeights_3 (some m.1) e.1 = 1 from h1, mul_one]
    · rw [show canonicalHeights_3 (some a.1) e.1 = 0 from h0 a c, mul_zero]; exact (Submodule.mem_iInf _).1 x1.2 ⟨a, c⟩)
  rw [← z2Impl] at powBoundInProof_2
  have e2 : ThetaGaloisOrbits.idealSpan_2 e.1 m' = Rat.divInt w z := by
    rw [Rat.divInt_eq_div, eq_div_iff powBoundInProof_2, w2Impl, show x = (z : ℚ) • e.1 from congrArg Subtype.val ex, map_smul, mul_comm]
    rfl
  have h2 := (subalgebraInProof_51 hB (Nat.zero_le R) hr le_rfl).2.2.2.1
  rw [← Int.natCast_natAbs] at z1Impl
  rw [e2]
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 powBoundInProof_2)) (Int.natCast_dvd.1 (Rat.den_dvd w z))).trans
    ((Nat.cast_le.1 z1Impl).trans (SiegelOptimalBounds.polynomialIdentity_2 hB (Le.mono ((Le.subInProof_2 h2).mul (Le.mul Le.ackBound (((valuationSubringCardFactorial _ _ h2).mono (j := 11)).val
      (((valuationSubringCardFactorial _ _ h2).val (Le.subInProof_2 (SiegelOptimalBounds.rBound 1 R))).add Le.ackBound)))))))
theorem aMembershipSubalgebra (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {M R : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (hB : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hr : r ≤ R) :
    D.EncArrTopEncData (detEqUniv g r) (E 9 R) := by
  obtain ⟨𝔭, T, a, e, p⟩ := C.aMembership_18 G l (g := g) (r := r)
  obtain ⟨f, pf, hf⟩ := existsValuationSubring_2 l.extInProof_7 _ (subalgebraInProof_51 hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) fun A => ⟨a.2.1 A, p A⟩
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  refine ⟨𝔭, T, a, oneMulVecSubmodule (wordInProof this (SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 hB (pf.val Le.ackBound).mono))), ?_⟩
  rw [e]
  refine Set.Subset.antisymm (fun _ h => xMembership _ h) ?_
  rintro _ ⟨γ, h, T', h', rfl⟩
  exact arithmeticActionMembership G l (baseVarInProof_2 l h) h'
end OptimalSubvarieties.PolynomialBounds

namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
open Finsupp (degree mapDomain linearCombination)
open SiegelOptimalBounds (Le)
theorem hgHKInProof (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl) (cl : IsDomainHenselianLocalRingCondition) : MixedSiegelBounds.ValuationConditionSubCondition_2 := by
  intro g M c₁ 𝒯 hg r 𝔲 R hB hg' hr hM subIsSymm sp
  obtain ⟨K, t, hK', hK, hφ⟩ := PolynomialBounds.uLeCard hB hr sp
  classical
  have b := submoduleInProof_8 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := aMembership_18 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let A : Set (elimAddCases g r M →₀ ℕ) := {β | ∀ v ∈ subgroupEquiv 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (Ox r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [singleEqInr, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have inlInr_2 : 0 < Fintype.card (Ox r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  have submoduleMatrix : Fintype.card (Ox r) * (K + 1) ≤ SiegelOptimalBounds.E 3 R := SiegelOptimalBounds.polynomialIdentity_2 hB (Le.mul (Le.lamInProof_2 (PolynomialBounds.cardLeAdd_21 r)
    (((Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 hr)).mul (Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 hr))).add Le.ackBound)) ((Le.subInProof_2 hK').add Le.ackBound))
  generalize Fintype.card (Ox r) * (K + 1) = N at dA inlInr_2 submoduleMatrix
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have n1 : n ≤ SiegelOptimalBounds.E 4 R := by
    have := Fintype.card_le_of_injective (fun (i : Fin n) (k : elimAddCases g r M) => (⟨(e.symm i).1 k,
      Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (dA _ (e.symm i).2).le)⟩ : Fin (N + 1))) fun i j h =>
        e.symm.injective (Subtype.ext (Finsupp.ext fun k => Fin.mk.inj (congrFun h k)))
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at this
    exact this.trans (SiegelOptimalBounds.polynomialIdentity_2 hB (((Le.subInProof_2 submoduleMatrix).add Le.ackBound).pow (Le.subInProof_2 (SiegelOptimalBounds.up (MixedSiegelBounds.R.cardBound_29 hB hg' hr hM)))))
  obtain ⟨α, hα, ixImpl⟩ : ∃ α : Fin n → elimAddCases g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', DegreeSumCondition 𝔲 (α i) (α i') := fun i i' => elimIff_4.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : Ox r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => ixImpl (inrGtEqMatrix c fun _ => K + 1) fun v _ => by rw [sumIdentity_96, dIdentity_2]
  choose ι hι using fun c (k : elimAddCases g r M) => ixImpl (inrGtEqMatrix c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sumIdentity_96, map_add, dIdentity_2, finsuppEqSingle_2, up]
  choose matrixInProof hp using fun c i => ixImpl (inrGtEqMatrix c (valuationLePow (α i))) fun v h => by rw [← hα i v h, sumIdentity_96, dIdentity_2, sumIdentity_96]
  have starRingEndEqNorm : ∀ c β, β + degree β • α (i₀ c) = inrGtEqMatrix c (valuationLePow β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, finsuppEqSingle_2, singleEqFinsupp]
      conv_lhs => rw [← up k.1]
      simp only [map_add, singleEqFinsupp, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (Ox r → ℤ)), ∃ (m : ℕ) (d : Ox r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ inrGtEqMatrix c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (Ox r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : Ox r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ inrGtEqMatrix c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := ixImpl (inrGtEqMatrix c fun o => (K + 1 + a o).toNat) fun v hvImpl => by
        rw [sumIdentity_96, dIdentity_2, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v hvImpl, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h1Impl, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h1Impl]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have evalIdentityNeZero_4 : ∀ {x : elimAddCases g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, finsuppAntidiagIffDegree x (inrGtEqMatrix c d) ≠ 0 := fun h d => by
    rw [prodIdentity_16]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ detEqUniv g r, ∀ s : Finset (elimAddCases g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, DegreeSumCondition 𝔲 β β') →
      ∃ (γ : elimAddCases g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : Ox r → ℕ), ∀ o, valuationLePow β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (valuationLePow β₀), fun o => _ - valuationLePow β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (inrGtEqMatrix c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (valuationLePow β o : ℤ) - valuationLePow β₀ o) ((hφ _).2 fun v hvImpl => by
        have := elimIff_4.1 (hs β hβ β₀ hβ₀) v hvImpl
        rw [sumIdentity_96, sumIdentity_96, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : inrGtEqMatrix c (valuationLePow β) + inrGtEqMatrix c d₀ + m • α (i₀ c) = inrGtEqMatrix c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + inrGtEqMatrix c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = inrGtEqMatrix c (valuationLePow β) + inrGtEqMatrix c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [starRingEndEqNorm]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨inrGtEqMatrix c d₀ + m • α (i₀ c), degree z₀, supportIff_2.1 (by
      rw [addEqMul_7, powIdentity_60, h₀]; exact mul_ne_zero (evalIdentityNeZero_4 hc _) (pow_ne_zero _ (evalIdentityNeZero_4 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right inlInr_2 ?_)
    rw [← degreeIdentity_6 dg, ← degreeIdentity_6 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : Ox r → toLexInProof g M, ∀ i, (∀ x : elimAddCases g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → finsuppAntidiagIffDegree x (α i) ≠ 0) → i ∈ V, subIsSymm,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, elimInrGt⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, ackBound_4, hρ⟩ => ?_, ?_⟩,
    fun π i => ixImpl _ fun v h => ?_, hom, gen⟩, n1, fun i => (dg i).trans_le (SiegelOptimalBounds.up submoduleMatrix)⟩
  · choose c hc using (b.off T hT).2
    exact evalIdentityNeZero_4 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => finsuppAntidiagIffDegree (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 elimInrGt i (hc i h)
    have powEqHasAntidiagonal : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → finsuppAntidiagIffDegree y z = finsuppAntidiagIffDegree y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right inlInr_2 (by rw [← degreeIdentity_6 dg, ← degreeIdentity_6 dg, e])))) fun T _ => by
          rw [map_sub, evalEqMul, evalEqMul, linearCombinationIdentity, linearCombinationIdentity, e, sub_self]
      rwa [map_sub, evalEqMul, evalEqMul, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, vAddRingChar⟩ := existsSubmoduleSpan (Set.range fun o i => (valuationLePow (α i) o : ℚ)) (fun i => y (matrixInProof c i))
      (fun i => hc _ fun x _ h => hp c i ▸ evalIdentityNeZero_4 h _) fun p q h => by
        have := powEqHasAntidiagonal (∑ i, Finsupp.single (matrixInProof c i) (p i)) (∑ i, Finsupp.single (matrixInProof c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (inrGtEqMatrix c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (valuationLePow (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [sumEqProd_2, finsuppEqPow_2] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have y0Impl : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ evalIdentityNeZero_4 h _
    have y1Impl : ∀ k, (∀ x : elimAddCases g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (valueNeZero _) (hc _ fun x a a' => by
      rw [hι, addEqMul_7, finsuppEqPow_2, pow_one]; exact mul_ne_zero (evalIdentityNeZero_4 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      y1Impl _ fun x a _ => a u h⟩, fun o => ⟨c o, y1Impl _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, evalIdentity_8]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change finsuppAntidiagIffDegree _ _ = 0
              rw [h₀, prodIdentity_16]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := evalIff (M := M) l b1Impl hT fun o => mul_ne_zero (valueNeZero (τ o))
              (evalIdentityNeZero_4 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← mvPolynomialIdentity_2 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change finsuppAntidiagIffDegree _ _ = _; rw [hι, addEqMul_7, finsuppEqPow_2, pow_one])
        rw [map_mul, eval_X, evalIdentity_8] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left y0Impl
    refine ⟨T, hT, mulNeZeroSmulSmul (powNeZeroDegreeIdentity dg par) (invNeZeroSmulSmul ⟨y (i₀ c) ^ N, pow_ne_zero _ y0Impl, funext fun i => ?_⟩)⟩
    have := powEqHasAntidiagonal (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (matrixInProof c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← starRingEndEqNorm, dg])
    simp only [addEqMul_7, finsuppEqPow_2, pow_one, mapDomainIdentity] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, vAddRingChar]
    refine (mulIdentity_147 _ _ _).trans ?_
    rw [finsuppInductionLinearGt, sumIdentity_96]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', DegreeSumCondition 𝔲 β β' → finsuppAntidiagIffDegree (co M T') β * finsuppAntidiagIffDegree (co M T) β' = finsuppAntidiagIffDegree (co M T') β' * finsuppAntidiagIffDegree (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := aevalIdentity_36 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, optionEquivLeftEqZero α (co M T') (j i) = ρ ^ e * ∏ i, optionEquivLeftEqZero α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (finsuppAntidiagIffDegree (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (elimIffSumIdentity (by simp))
    obtain ⟨w, hw, vAddRingChar⟩ := existsSubmoduleSpan (subgroupEquiv 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prodIdentity_16]
        rw [div_eq_div_iff (evalIdentityNeZero_4 hc _) (evalIdentityNeZero_4 hc _)]
        exact cr _ _ (elimIff_4.2 fun v hvImpl => by rw [sumIdentity_96, sumIdentity_96, dIdentity_2, dIdentity_2, h v hvImpl])
    obtain ⟨a, S, m, e2⟩ := submoduleMatrixEqAdd hw
    obtain ⟨m', e3Impl⟩ := distBoundEqMul_2 l b1Impl hT (isSymmInProof_3 subIsSymm m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, valueNeZero a, funext fun k => by
      rw [e1, Pi.smul_apply, e3Impl, vAddRingChar, e2, addEqMul, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (submoduleSubmoduleEqSubmodule l subIsSymm hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine mulNeZeroSmulSmul ?_ (powNeZeroDegreeIdentity dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (submoduleSubmoduleEqSubmodule l subIsSymm hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, valueNeZero (powBoundInProof_16 (α (i₀ c)) S), funext fun i =>
      (distBoundEqPowBound l b1Impl hT (isSymmInProof_3 subIsSymm m) (α i)).trans (by rw [powBoundIdentity_2 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp
end OptimalSubvarieties.C

namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField
open SiegelOptimalBounds (Le)
variable {g r : ℕ}
theorem starIdentityLie (l : submoduleFrame) : MixedSiegelBounds.SubmoduleSpanCondition_15 := by
  intro g r 𝔲 c sp
  have fix : ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∀ A ∈ detNeAlgebraMap g 𝔲, derivationInProof γ.1 * A * derivationInProof γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.extInProof_7 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.extInProof_10 g r).1 ℚ).1 _).1 ((l.extInProof_10 g r).2.2.1 γ hγ).1
    have := (((l.extInProof_10 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [SubringIsHomogeneousOneData])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← mulIdentity_12, mul_inv_cancel, show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [bkImpl]
  obtain ⟨γ₀, h0, hc⟩ := PolynomialBounds.oneMulVecSubmodule (PolynomialBounds.toSubmoduleInProof_9 (g := g) l.extInProof_7 sp)
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have finrankEqProd := normalizerBound_3 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (detNeAlgebraMap g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((detNeAlgebraMap g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (finrankEqProd hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (finrankEqProd hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : detNeAlgebraMap g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := detNeAlgebraMap g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
theorem isAlgebraicLeN_2 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯)
    {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {R : ℕ} (hB : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hr : r ≤ R) (sp : SubmoduleSpanCondition 𝔲 R) :
    ∃ n : ℕ, n ≤ SiegelOptimalBounds.E 3 R ∧ ∀ p ∈ detEqUniv g r, ∃ T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p, matrixInProof_2 M 𝔲 T ∧
      ∀ (k : snocLast) [NumberField k], ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (rtImpl (OptimalSubvarieties.co M T) i)) ∧ (numberFieldHeight k (rtImpl (OptimalSubvarieties.co M T))).ncard ≤ n := by
  classical
  have hu : IsSymmSubCondition 𝔲 := D.symm
  have submoduleInProof_8 := b.extInProof_2 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := bijectiveGtIdealSpan hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ submoduleMatrix_6 ℂ 𝔲, ∀ m', mvPolynomialGt S (some m') = ∑ m : s, mvPolynomialGt S (some m.1) * idealSpan_2 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', idealSpan_2 (∑ m : s, idealSpan_2 A m.1 • e m).1 m' = ∑ m : s, idealSpan_2 A m.1 * idealSpan_2 (e m).1 m' := fun m' => by
        simp [idealSpan_2, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, idealSpan_2 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, idealSpan_2 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [idealSpanIdentity_20]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [mvPolynomialGt]
    | add x y _ _ a b => simp only [addIdentity_447, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [mulIdentity_196, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × PrimrecConstCondition r, (idealSpan_2 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : Ox r => Polynomial.nthRootsFinset q (1 : ℂ)
  have r2 : Le 1 (SiegelOptimalBounds.E 2 R) (r * r) := (Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 hr)).mul (Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 hr))
  have q1Impl : Le 4 (SiegelOptimalBounds.E 2 R) q := Le.lamInProof_2 (Finset.prod_le_pow_card _ _ (SiegelOptimalBounds.E 2 R) fun x _ =>
    PolynomialBounds.idealSpanBound hB hr sp hs.1 (e x.1) x.1 ((congrFun (he x.1) x.1).trans (Pi.single_eq_same _ _))
      (fun a c => (congrFun (he x.1) a).trans (Pi.single_eq_of_ne c _)) x.2)
    ((Le.subInProof_2 le_rfl).pow (Le.lamInProof_2 (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul ((Finset.card_le_univ s).trans (PolynomialBounds.cardLeMul_12 r)) (PolynomialBounds.cardLeMul_12 r)) (r2.mul r2)))
  refine ⟨Ω.card, SiegelOptimalBounds.polynomialIdentity_2 hB (Le.lamInProof_2 ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ q fun _ _ =>
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q 1)))
      (q1Impl.pow (Le.lamInProof_2 (PolynomialBounds.cardLeAdd_21 r) (r2.add Le.ackBound)).mono).mono), fun p hp => ?_⟩
  choose cc hc using (submoduleInProof_8.off p hp).2
  let t : s → ℂ := fun m => Complex.log (OptimalSubvarieties.co M p (none, cc none) / OptimalSubvarieties.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : Pt r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ submoduleMatrix_6 ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ detEqUniv g r, OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T = _ := fun T h => (((l.extInProof_3 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have addMembership : p + distBound_6 g S ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have elimIff : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : OptimalSubvarieties.co M (p + distBound_6 g S) (none, cc none) ≠ 0 := by
    rw [distBoundEqMul l b.hB1 M hu hp hS, valueEqZero_247, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, OptimalSubvarieties.co M (p + distBound_6 g S) (some m, cc (some m)) = OptimalSubvarieties.co M (p + distBound_6 g S) (none, cc none) := fun m hm => by
    have : mvPolynomialGt S (some m) = t ⟨m, hm⟩ := by
      have : mvPolynomialGt S (some m) = ∑ a : s, t a * mvPolynomialGt ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, mvPolynomialGt, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, idealSpanIdentity_20, show ∀ a : s, idealSpan_2 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [distBoundEqMul l b.hB1 M hu hp hS, distBoundEqMul l b.hB1 M hu hp hS, valueEqZero_247, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ elimIff,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, addMembership, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := addMembership.1
  generalize p + distBound_6 g S = T at n0 n1 hk hT ⊢
  have sub : numberFieldHeight k (rtImpl (OptimalSubvarieties.co M T)) ⊆ (fun ω : Ox r → ℂ => rtImpl fun i : elimAddCases g r M => OptimalSubvarieties.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, cjImpl⟩ := b.conjInProof g r M hg.maxIdentity.1 hg.overSpec σ (hσ _ (by rw [SiegelModularVarieties.mvPolynomialInProof_7, powEqMvPolynomial hg.maxIdentity.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' cjImpl.2.1).1 (simpAllOneNeZero (D.evalIffFilter hT)
      ((subNeIffGt (neIffDegree D cjImpl)).trans (funext fun i => hσ _ (hk i))))
    have e2 := subNeIffGt cjImpl
    rw [e1, mulDivMulLeftEq (((submoduleInProof_8.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (distBoundEqMul l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (mvPolynomialGt S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [valueEqZero_247, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (mvPolynomialGt S' (some m.1) * idealSpan_2 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [rtImpl, n1 _ m.2, valueEqZero_247, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (idealSpan_2 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × PrimrecConstCondition r => (idealSpan_2 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : mvPolynomialGt S' (some m.1) = 2 * n := mul_left_cancel₀ elimIff (by linear_combination hn)
      have d : ((idealSpan_2 (e m).1 m' : ℚ) : ℂ) * (idealSpan_2 (e m).1 m').den = (idealSpan_2 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (idealSpan_2 (e m).1 m')
      exact ⟨n * w * (idealSpan_2 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * mvPolynomialGt S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (rtImpl (OptimalSubvarieties.co M T) i) := (G.f.coeffX_4 k.toSubfield (SiegelModularVarieties.hPowIdentity_8.countableInProof_2 _ fun a h => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
theorem algebraMapIdentity_48 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (idealIdentity : MixedSiegelBounds.SubringSubCondition_2) : MixedSiegelBounds.SubringConditionSubmoduleSubmodule := fun g M lv r 𝔲 D R finiteTypeEqSpec p hp => by
  obtain ⟨hB, -, hr, -⟩ := finiteTypeEqSpec.1.factorialBound lv
  obtain ⟨n, n1, h⟩ := isAlgebraicLeN_2 G l b (idealIdentity g M lv).good D hB hr finiteTypeEqSpec.2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h p hp
  exact ⟨T, h1, h2, fun k _ a b => ⟨(h3 k a b).1, (h3 k a b).2.trans (SiegelOptimalBounds.up n1)⟩⟩
end OptimalSubvarieties.ThetaGaloisOrbits
