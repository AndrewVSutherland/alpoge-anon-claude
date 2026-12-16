import P.AbcPolynomialMethod.WittTaylorShifts.ZifyDegree
import P.AbcPolynomialMethod.WittTaylorShifts.SpecCommRingCat

section

noncomputable section

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps

open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberFieldAbc.IsLocalRingIsAdicCompleteCondition
  NumberFieldAbc.IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3
open NumberFieldAbc.GrowthSteps.AdjugateFilterNeTheory

section MvPowerSeriesCondition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem matrixGtPderiv (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (valuationLtOne_15 p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem valuePos_77 {m : ℕ} (v : Fin s × Fin m) : 0 < SharpInequalityReduction.elimInProof_12 p v := by
  unfold SharpInequalityReduction.elimInProof_12
  have := (Fact.out : p.Prime).pos
  positivity

private theorem totalDegreeLeG {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (valuationLtOne_15 p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.pderivEqZero l (f
      i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem algebraMapEqR {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem preIdentity_2 {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebraMapEqR ⟨0, map_zero _⟩, map_zero])

end MvPowerSeriesCondition

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem fractionRingMvPolynomial_4 {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (valuationLtOne_15 p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    arithmeticInProof_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolynomialInProof_29 (submoduleInProof_137 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (SharpInequalityReduction.elimInProof_12 p)
            1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      arithmeticInProof_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolynomialInProof_29 (carrierAlgebraMap (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det)
          (SharpInequalityReduction.elimInProof_12 p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k +
              1)) ∧
      arithmeticInProof_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolynomialInProof_29 (AdjugateFilterNeTheory.depInProof_4 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p
            f).det hΔ)
          (SharpInequalityReduction.elimInProof_12 p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairIdentity_2
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hd0Impl : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (SharpInequalityReduction.mvPolynomialInProof_51 F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (SharpInequalityReduction.mvPolynomialInProof_51 F (t + 1) m)).injective p
  set S := SharpInequalityReduction.mvPolynomialInProof_51 F (t + 1) m with hS
  have hcSImpl : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have hLtInProof_10 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (submoduleInProof_137 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((valuationLtOne_15 p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using adjugateLeMul (valuationLtOne_15 p f) (totalDegreeLeG f hf) i l
  have hinv : ∀ k i l, algebraMapDet p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [algebraMapDet, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd0Impl, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), mvPolynomialInProof_74 (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [mvPolynomialInProof_74, hk, dite_true]
  have hCastPosIdentity : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hToNatEqAlgebraMap : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (carrierAlgebraMap (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have hPowEqAlgebraMap_2 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (AdjugateFilterNeTheory.depInProof_4 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have hMulDistinct_2 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have hNatDegreeBound : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨powMembership_6 (F := F) p f g hf m _ (monotoneMvPolynomial_2 (monotoneSubmodule F) _ _)
    (fun r => by rw [hcSImpl]; exact mvPolynomialMembership_4 _ _ (hLtInProof_10 _ le_rfl)) 0 1 0 0
    (fun l => mvPolynomialMembership_4 _ _ (hLtInProof_10 _ le_rfl))
    (fun k i l => mvPolynomialMembership_4 _ _ (hLtInProof_10 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert mvPolynomialMembership_3 (submoduleInProof_137 F) (SharpInequalityReduction.elimInProof_12 p) 1 (l, ⟨k, hk⟩) using 2
      simp [SharpInequalityReduction.elimInProof_12])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPolynomial_2 (monotoneInProof_17 Δ) _ _)
      (fun r => by
        rw [hcSImpl]
        exact mvPolynomialMembership_4 _ _ (hToNatEqAlgebraMap _ (algebraMap K R r) le_rfl (by simp [hMulDistinct_2])))
      0 2 1 1
      (fun l => mvPolynomialMembership_4 _ _ (hToNatEqAlgebraMap _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => mvPolynomialMembership_4 _ _ (by
        rw [hNatDegreeBound]
        exact hToNatEqAlgebraMap _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPolynomial_2 (monotoneInProof_17 Δ) _ _ ?_
          (mvPolynomialMembership_3 (carrierAlgebraMap (L := F) Δ) (SharpInequalityReduction.elimInProof_12 p) 0 _)
        have := hCastPosIdentity k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPolynomial_2 (monotoneDep Δ hΔ) _ _)
      (fun r => by
        rw [hcSImpl]
        exact mvPolynomialMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (algebraMap K R r) (by simp [hMulDistinct_2])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => mvPolynomialMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => mvPolynomialMembership_4 _ _ (hPowEqAlgebraMap_2 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((valuationLtOne_15 p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [hCastPosIdentity k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPolynomial_2 (monotoneDep Δ hΔ) _ _ ?_
          (mvPolynomialMembership_3 (AdjugateFilterNeTheory.depInProof_4 (L := F) Δ hΔ) (SharpInequalityReduction.elimInProof_12 p) 0 _)
        have := hCastPosIdentity k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section hexistsInProof

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem fractionRingMvPolynomial_5 {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (valuationLtOne_15 p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det ^ (2 *
          SharpInequalityReduction.elimInProof_12 p v)) *
        arithmeticInProof_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ^ (2 * SharpInequalityReduction.elimInProof_12 p v) * (x v.1).coeff
        (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (SharpInequalityReduction.mvPolynomialWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairIdentity_2
  obtain ⟨hι, hgen⟩ := letIInProof_6 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let unitGt : Fin (t + 1) × Fin m → U := fun v' =>
    (SharpInequalityReduction.mvPolynomialWittVector p K (specCommRingCat p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have hRenameIdentity_4 : rename
      (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * SharpInequalityReduction.elimInProof_12 p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ unitGt (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2
  have hMvPolynomialIdentity_11 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have hContinuousAtEqContinuousAtConst : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, hMvPolynomialIdentity_11, aeval_X]
  have hMatrixIdentity_18 : ∀ v', ψ (unitGt v') = (SharpInequalityReduction.mvPolynomialWittVector p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have hmapImpl := wittVectorEqSubfield p ψ (specCommRingCat p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (specCommRingCat p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact hMvPolynomialIdentity_11 l n
    rw [hx] at hmapImpl
    rw [← hmapImpl, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← hMvPolynomialIdentity_11, ← map_pow, ← map_mul, hRenameIdentity_4, ← AlgHom.coe_toRingHom, eval₂_comp_left, hContinuousAtEqContinuousAtConst]
  congr 1
  funext v'
  exact hMatrixIdentity_18 v'

end hexistsInProof

theorem eqZeroOrPos_3 : PrimeCharPCondition_29 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hHexists : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A),
      (SharpInequalityReduction.mvPolynomialWittVector p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det := by
    intro A _ _ x
    rw [coeffEqAeval_3, matrixGtPderiv]
  by_cases hΔ : (valuationLtOne_15 p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [hHexists, hΔ, map_zero, zero_pow (by have := valuePos_77 (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairIdentity_2
  set d : F := algebraMap R F Δ with hd
  have hCastPosIdentity : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := detLeCard_2 (valuationLtOne_15 p f) (fun _ => g) (totalDegreeLeG f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hWdef : ∀ v : Fin (t + 1) × Fin m,
      ((SharpInequalityReduction.elimInProof_12 p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) :=
          fun v => by
    simp [SharpInequalityReduction.elimInProof_12]
  let ξ : Fin (t + 1) × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 F (t + 1) m :=
      fun v => arithmeticInProof_85 (F := F) p f m v.2 v.1
  let finiteIndexInProof : Fin (t + 1) × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 F (t + 1) m :=
      fun v => C (d ^ (2 * SharpInequalityReduction.elimInProof_12 p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have integerInProof_16 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' integerInProof_16, pow_add, Nat.add_sub_cancel' integerInProof_16]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (finiteIndexInProof v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (fractionRingMvPolynomial_4 f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * SharpInequalityReduction.elimInProof_12 p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * SharpInequalityReduction.elimInProof_12 p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := hCastPosIdentity v.2
      have hw := hWdef v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 R (t + 1) m := fun v =>
    ∑ b ∈ (finiteIndexInProof v).support, monomial b (pre ((finiteIndexInProof v).coeff b))
  have hPowerSeriesIdentity_3 : ∀ v b, (η v).coeff b = pre ((finiteIndexInProof v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, preIdentity_2 hinj]
  have hAlgebraMapIdentity_72 : ∀ v, map (algebraMap R F) (η v) = finiteIndexInProof v := fun v => by
    ext b
    rw [coeff_map, hPowerSeriesIdentity_3, algebraMapEqR (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, hPowerSeriesIdentity_3] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * SharpInequalityReduction.elimInProof_12 p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, preIdentity_2 hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((fractionRingMvPolynomial_4 f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [hWdef] at h1
    push_cast at h1 ⊢
    linarith
  · rw [hPowerSeriesIdentity_3]
    have hr := (fractionRingMvPolynomial_4 f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * SharpInequalityReduction.elimInProof_12 p v) = algebraMap R F (pre ((finiteIndexInProof v).coeff
        b)) := by
      rw [algebraMapEqR (hexists v b)]
      change _ = (C (d ^ (2 * SharpInequalityReduction.elimInProof_12 p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases totalDegreeEqZero_3 Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((finiteIndexInProof v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * SharpInequalityReduction.elimInProof_12 p v : ℕ) : ℤ) := by
        have hw := hWdef v
        have hq := hCastPosIdentity v.2
        have hLe_2 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * SharpInequalityReduction.elimInProof_12 p v ≤ 4 * (t + 1 + 1) * (g + 1) *
          SharpInequalityReduction.elimInProof_12 p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [hHexists]
    exact fractionRingMvPolynomial_5 f m hΔ η hAlgebraMapIdentity_72 A x v

end ExplicitBounds.NumberFieldAbc.GrowthSteps
