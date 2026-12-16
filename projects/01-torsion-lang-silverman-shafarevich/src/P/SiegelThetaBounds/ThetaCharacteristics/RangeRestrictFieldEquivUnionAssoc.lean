import P.SiegelThetaBounds.ThetaCharacteristics.MatrixIdentity
import P.SiegelThetaBounds.ThetaCharacteristics.EvenQuotientGroup

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
open Matrix Complex SiegelModularVarieties.colIdentityMemValuationSubring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.IntegralClosureBounds (submoduleMatrix_5)

theorem rankLeAdjoin {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem existsAutFieldRange (aut : F.SubfieldCountableCondition) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem dvdDvdEq (t0 : InlInrCondition_2) {M l : ℕ} (analyticAtInProof : 0 < l) (c₀ : toLexInProof g M) (τ : Pt g) {a b : LtImpl g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : detNeAlgebraMap l c₀ τ a = detNeAlgebraMap l c₀ τ b := by
  rw [detNeAlgebraMap, detNeAlgebraMap, submoduleEqMul_2, submoduleEqMul_2, submoduleMatrixNeGt t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem matrixEqPow_4 {l : ℕ} (n : ℤ) : matrixInProof_49 (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [matrixInProof_49, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev Dt (g M l : ℕ) := Fin (8 * M ^ 2) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → Fin (32 * l ^ 2))
def mapDomainEqDegree {M l : ℕ} (c₀ : toLexInProof g M) (τ : Pt g) (d : Dt g M l) (a : LtImpl g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * detNeAlgebraMap l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem existsElimPowBound (uniformPoints_3 : SubringSpanBoundCondition) (t0 : InlInrCondition_2) {M l : ℕ} (lv : subringInProof g M) (analyticAtInProof : 0 < l) {c₀ : toLexInProof g M} {τ : Pt g}
    (h : τ ∈ pNeEval g) (n0 : spanBound M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (matrixIdentity_3 M c₀ τ c) = matrixIdentity_3 M c₀ τ c) : ∃ d : Dt g M l, ∀ a, σ (detNeAlgebraMap l c₀ τ a) = mapDomainEqDegree c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have powBoundInProof_23 : 0 < 8 * M ^ 2 := by positivity
  have lieInProof_7 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := uniformPoints_3 g M lv σ c₀ τ h τ h n0 z r
  have z1Impl : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (isPrimitiveRoot powBoundInProof_23).pow_eq_one
  replace hk := hk l _ lieInProof_7 dvd_rfl
  generalize u _ = A at hk
  have b0Impl : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k powBoundInProof_23⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (b0Impl _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, mapDomainEqDegree, ← pow_eq_pow_mod k z1Impl]
  refine congrArg _ (dvdDvdEq t0 analyticAtInProof _ _ (subDivisibility_4 (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (b0Impl _)]
  exact Int.dvd_self_sub_emod

theorem subfieldClosure (uniformPoints_3 : SubringSpanBoundCondition) (aut : F.SubfieldCountableCondition) (t0 : InlInrCondition_2) : BinaryPolynomialIsAlgClosedCondition := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + (8 * M ^ 2 + 7 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G finsuppAntidiagIffDegree logLeSubmodule analyticAtInProof ⟨⟨s1, s2, n1, n2Impl, ez, euImpl⟩, rtImpl, subIsSymm⟩
  have lieInProof_7 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨lieInProof_7.ne'⟩
  have pr := isPrimitiveRoot lieInProof_7
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := finsuppAntidiagIffDegree.basis.isAlgebraic_field
  have toXInProof : Countable (submoduleMatrix_5 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have algebraMapInProof : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (submoduleMatrix_5 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [rtImpl, rtImpl, matrixEqPow_4, matrixEqPow_4, zpow_natCast, e])⟩)
  have f2 : ∀ (U : LtImpl g → L) τ, (∀ a, G.j (U a) = detNeAlgebraMap l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    hPowIdentity_8.rangeInProof_31 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact dvdDvdEq t0 analyticAtInProof _ _ fun i => ⟨b i, by simp⟩)
  have f3Impl := ((f1.union (f2 _ _ fun a => (subIsSymm a).1)).union (f2 _ _ fun a => (subIsSymm a).2)).to_subtype
  let E := IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (submoduleMatrix_5 T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPositionImpl.K, ← Set.union_assoc, ← Set.union_assoc]
  have contDiffAtInProof : FiniteDimensional (submoduleMatrix_5 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have addSubmonoidInProof_2 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := rankLeAdjoin (D := Fin (32 * l ^ 2) × Dt g M l × Dt g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = mapDomainEqDegree c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = mapDomainEqDegree c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := existsAutFieldRange aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := existsElimPowBound uniformPoints_3 t0 lv analyticAtInProof s1 n1 (σ := s) (ez ▸ fx _) fun c => (euImpl c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := existsElimPowBound uniformPoints_3 t0 lv analyticAtInProof s2 n2Impl (σ := s) (ez ▸ fx _) fun c => (euImpl c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, rtImpl, matrixEqPow_4, map_zpow₀, e],
        fun a h => by rw [hs, (subIsSymm a).1, hd], fun a h => by rw [hs, (subIsSymm a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (submoduleMatrix_5 T) E K, (Module.finrank_mul_finrank (submoduleMatrix_5 T) E K).ge.trans ?_⟩
  have b1Impl : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have b2Impl : Fintype.card (Dt g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left b1Impl _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (finsuppAntidiagIffDegree.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1Impl (Nat.mul_le_mul b2Impl b2Impl)))

end SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
