module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.GradedReductionModels.MvPolynomialDen
public import P.ThetaNullHeights.SizedThetaPresentations.MvPolynomialEqCoord
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.NonZeroDivisorsMembership
public import P.ThetaNullHeights.GradedReductionModels.NonZeroDivisorsMembership

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.AbelianHeights Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

def rangeInProof_13 (G : ℕ → ℕ) (s N supportLeLog : ℕ) : ℕ := N * supportLeLog * (G (2 * G (G (2 * G s ^ 2))))!

set_option maxHeartbeats 400000 in
theorem denMemNonZeroDivisors {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ}
    (T : ConeConeFrameData g M) (hs : LevelCardFrameConeData T s) {N : ℕ} (hN : 0 < N) (hNsImpl : N ∣ (G s)!)
    {F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g} (hF : T.AddSubmonoidIsOpenIsOpenAnalyticOn N F)
    (hcoord : ∀ a, ∃ c, F.coord a = algebraMapSubalgebraOpens M c) (hcard : card F.carrierInProof_3 ≤ s) (i : F.Open)
    (a c : F.carrierInProof_3) (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) L]
    [Algebra (localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) L] (S : Submonoid (k ⊗[ℤ] localizationAwayMap (SubalgebraOpensCarrier g) (F.den i))) [IsLocalization S L]
    (hk : ((G (2 * G (G (2 * G s ^ 2))))! : k) ≠ 0)
    (hAlgebraMapIdentity_8 : ∀ b : localizationAwayMap (SubalgebraOpensCarrier g) (F.den i), algebraMap (localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) L b = algebraMap (k ⊗[ℤ] localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) L (1 ⊗ₜ b))
    (x : chartImpl (localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) F.coord c) (hx : (x : SubalgebraOpensCarrier g) = F.coord a / F.coord c) :
    (1 : L) ⊗ₜ[localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)] x ∈ nonZeroDivisors (L ⊗[localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)] chartImpl (localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) F.coord c) := by
  obtain ⟨τ, _, y, hy, ι, _, w, π, hw, hπ, hkerImpl, hl⟩ :=
    mvPolynomialEqCoord hG hT T hs hN hNsImpl hF hcoord hcard i c
  choose l hla hAlgebraMapNeZero using hl
  obtain rfl : π (X (l a)) = x := Subtype.ext ((hla a).trans hx.symm)
  have H : ∀ (k' : Type) [Field k'], ((G (2 * G (G (2 * G s ^ 2))))! : k') ≠ 0 →
      (1 : k') ⊗ₜ[ℤ] π (X (l a)) ∈ nonZeroDivisors (k' ⊗[ℤ] chartImpl (localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) F.coord c) :=
    fun k' _ hk' => nonZeroDivisorsMembership_3 hG hT.2.2.1 hT.2.1.2.2.2.2.2.2.1
      (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy) w hw π hπ hkerImpl (l a) (hAlgebraMapNeZero a) k' hk'
  exact nonZeroDivisorsMembership_4 H k L S hk hAlgebraMapIdentity_8

theorem surjectiveEqCone_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ} (T : ConeConeFrameData g M)
    (hs : LevelCardFrameConeData T s) {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (hNsImpl : N ∣ (G s)!)
    {F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g} (hF : T.AddSubmonoidIsOpenIsOpenAnalyticOn N F)
    (hcoord : ∀ a, ∃ c, F.coord a = algebraMapSubalgebraOpens M c) (hcard : card F.carrierInProof_3 ≤ s) :
    ∀ p : ℕ, p.Prime → rangeInProof_13 G s N F.supportLeLog < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.NumberFieldFinrankCondition k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.idealMvPolynomial_14 T.root ω ∧
        (∀ P, ρ.red (T.cone.zMod_22 P) = π (map (Int.castRingHom k) P)) ∧
        ∀ d, ∀ x ∈ ρ.grade d, ∃ P, P.IsWeightedHomogeneous T.cone.expBound d ∧ π P = x := by
  classical
  intro p hp hpp k _ _ ω hω
  have hpos : 0 < rangeInProof_13 G s N F.supportLeLog :=
    Nat.mul_pos (Nat.mul_pos hN hF.hValuePos_21) (Nat.factorial_pos _)
  have hcast : ((rangeInProof_13 G s N F.supportLeLog : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [rangeInProof_13, Nat.cast_mul, ne_eq, mul_eq_zero, not_or] at hcast
  obtain ⟨⟨integerInProof_15, hUnivGtGood⟩, hnk⟩ := hcast
  have hCharPIdentity_2 : ¬p ∣ T.N₀ := fun h => integerInProof_15 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp hCharPIdentity_2 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.primeCastRingHom p hp hCharPIdentity_2).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have oneLeExpExp : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, hkill⟩ := T.cone.idealNeMvPolynomial T.hPolynomialMemCone hsep oneLeExpExp
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.expBound) := weightedGradedAlgebra k T.cone.expBound
  have hJImpl := T.cone.isHomogeneousWeightedHomogeneous ω T.rootIsWeightedHomogeneous
  have hden : ∀ i, T.cone.mvPolynomialDen T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, ConeConeFrameData.polynomialMvPolynomial_5, Cone.zModEqAlgebraMap]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr integerInProof_15)
      fun h => hch _ (T.hConeNotMem _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.idealMvPolynomial_14 T.root ω
    red := T.cone.mvPolynomialDen T.root ω
    grade := submoduleInProof_509 (weightedHomogeneousSubmodule k T.cone.expBound) (T.cone.idealMvPolynomial_14 T.root ω)
    submoduleIdentity := gradedAlgebraSubmodule _ _ hJImpl
    hAdjoinEqTop := ?adjoin
    hRedMemGrade := ?hGt_37
    hValueNeZero_8 := hUnivGtGood
    hRedNeZero_2 := hden
    hRedNeZero := ?jacobian
    qMemAlgebraMap := ?qMemAlgebraMap
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun P => rfl, fun d c hc => T.cone.isWeightedHomogeneousEqC hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.zMod_22 (X v), by
        rw [Cone.zModEqIdeal, MvPolynomial.map_X]⟩)
  case hGt_37 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.isWeightedHomogeneousEqR hF.hScaleEqPow_2 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvPolynomialIsWeightedHomogeneous _ hG))
  case jacobian =>
    intro f
    rw [hF.mulEqDerivative, Cone.zModEqIdeal]
    exact fun h => hW _ (hF.zMod_40 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case qMemAlgebraMap =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.idealMvPolynomial_14 T.root ω)
        (N : k)) := (IsUnit.mk0 _ integerInProof_15).map _
    obtain ⟨a, ha⟩ := hxy (hF.hOpenEquiv.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.hOpenEquiv.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, ConeConeFrameData.polynomialMvPolynomial_5, Cone.zModEqAlgebraMap, mul_pow,
      mul_assoc] at ha hb
    have hSequenceIdentity := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have hSequenceIdentity_2 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hSequenceIdentity.2).1
    exact vDvdU (fun h => hch T.k₁ (T.hConeNotMem _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) hSequenceIdentity_2 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : localizationAwayMap (SubalgebraOpensCarrier g) (F.den i), ∃ (m : ℕ) (r : T.cone.subalgebraInProof_17),
        algebraMap T.cone.subalgebraInProof_17 _ (F.den i) ^ m * b = algebraMap T.cone.subalgebraInProof_17 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := algebraMapIdentity_248
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.isLocalizationEqAlgebraMap he hkill (F.den i) hB (hden i) L hL
    exact denMemNonZeroDivisors hG hT T hs hN hNsImpl hF hcoord hcard i a c k L S hnk hcomp _ rfl

end Arithmetic.AbelianHeights.SizedThetaPresentations
