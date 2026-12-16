import P.InvariantKernelsAndNorms.FundamentalDomains.SubmoduleMatrixCondition
import P.InvariantKernelsAndNorms.FundamentalDomains.Matrix
import P.InvariantKernelsAndNorms.FundamentalDomains.Rep
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SubgroupCarrier
import P.PureShimuraVarieties.SiegelSets.EqvBij

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition MeasureTheory
open W (subgroupInProof_4 matrixInProof_6 submoduleResidueField)
variable {D : Dt} {r : ℕ} [hr : Fact r.Prime] [gp : Fact IsHomogeneousAevalCondition] {y : MatrixMvPolynomialCondition D.n ℝ}

variable (D) in
def subgroupSubgroupCarrier_2 (M : ℕ) : Subgroup (SubgroupCarrier D) where
  carrier := {g | ∃ γ ∈ D.subMembership M, g.1 = idealIdentity ℝ γ}
  one_mem' := ⟨1, one_mem _, idealIdentityEqOne.symm⟩
  mul_mem' := fun ⟨γ, a, e⟩ ⟨δ, b, f⟩ => ⟨γ * δ, mul_mem a b, (congrArg₂ (· * ·) e f).trans (idealIdentityIdentity_2 γ δ).symm⟩
  inv_mem' := fun ⟨γ, a, e⟩ => ⟨γ⁻¹, inv_mem a, inv_eq_right_inv (e ▸ (idealIdentityIdentity γ).1)⟩
variable (D r) in
def subgroupSubgroupCarrier : Subgroup (SubgroupCarrier D) where
  carrier := {g | ∃ α ∈ subfieldInProof_2 D r 3, g.1 = matrixInProof_4 α}
  one_mem' := ⟨_, subfieldMembership hr.1.pos (one_mem _), ((ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 1).trans idealIdentityEqOne).symm⟩
  mul_mem' := fun ⟨α, a, e⟩ ⟨β, b, f⟩ => ⟨α * β, mulIdentity_96 a b, (congrArg₂ (· * ·) e f).trans (mulIdentity_4 α β).symm⟩
  inv_mem' := fun ⟨α, a, e⟩ => (arithmeticActionEqPow a).imp fun β h => ⟨h.1, inv_eq_right_inv (by rw [e, ← mulIdentity_4, h.2, matrixEqOne])⟩
theorem subgroupEquiv_2 (g : SubgroupCarrier D) : AutomorphicForms.StarCastGtCondition D g.1 := ((gp.out D).2.2.1 g.1 g.2).1
theorem arithmeticActionIdentity_68 (g : SubgroupCarrier D) (y v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D (g.1 *ᵥ y) (g.1 *ᵥ v) = instValuationSubringMax D y v := by
  rw [instValuationSubringMax, MonodromyBounds.PbImpl.arithmeticActionIdentity_25 (subgroupEquiv_2 g).1, (MonodromyBounds.PbImpl.appEqS (subgroupEquiv_2 g).1 v).1, instValuationSubringMax]
theorem arithmeticActionIdentity_37 (g : SubgroupCarrier D) (y x : MatrixMvPolynomialCondition D.n ℝ) : derivLogDeriv D (g.1 *ᵥ y) (g.1 *ᵥ x) = derivLogDeriv D y x := by rw [derivLogDeriv, ← mulVec_sub, arithmeticActionIdentity_68, derivLogDeriv]
theorem matrixIffSubMembership (hu : ∀ α ∈ subfieldInProof_2 D r 3, matrixInProof_6 α ∈ subgroupInProof_4 D) : ∃ a : subgroupSubgroupCarrier D r →* FlipCondition D.n ℚ, (∀ δ, matrixInProof_4 (a δ) = δ.1.1) ∧
    (∀ α, α ∈ subfieldInProof_2 D r 3 ↔ ∃ δ, a δ = α) ∧ ∀ M δ, δ.1 ∈ subgroupSubgroupCarrier_2 D M ↔ ∃ γ ∈ D.subMembership M, isAlgebraicIff γ = a δ := by
  have i : Function.Injective (matrixInProof_4 : FlipCondition D.n ℚ → _) := Matrix.map_injective Rat.cast_injective
  choose a a1 a2 using fun δ : subgroupSubgroupCarrier D r => δ.2
  exact ⟨⟨⟨a, i ((a2 1).symm.trans matrixEqOne.symm)⟩, fun δ δ' => i (by rw [mulIdentity_4, ← a2, ← a2, ← a2]; rfl)⟩, fun δ => (a2 δ).symm,
    fun α => ⟨fun m => ⟨⟨⟨_, hu α m⟩, α, m, rfl⟩, i (a2 _).symm⟩, fun ⟨δ, e⟩ => e ▸ a1 δ⟩, fun M δ => exists_congr fun γ =>
      and_congr_right' ⟨fun e => i ((ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ).trans (e.symm.trans (a2 δ))), fun e =>
        (a2 δ).trans ((congrArg matrixInProof_4 e).symm.trans (ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ))⟩⟩
theorem subringInProof_39 {M : ℕ} (h : 3 ∣ M) : subgroupSubgroupCarrier_2 D M ≤ subgroupSubgroupCarrier D r := fun _ ⟨γ, a, e⟩ =>
  ⟨_, subfieldMembership hr.1.pos (subMembershipLePow h a), e.trans (ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ).symm⟩
theorem idealIdentityMemSubgroup (hu : ∀ α ∈ subfieldInProof_2 D r 3, matrixInProof_6 α ∈ subgroupInProof_4 D) {γ} (m : γ ∈ D.subMembership 3) : idealIdentity ℝ γ ∈ subgroupInProof_4 D :=
  ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 (K := ℝ) γ ▸ hu _ (subfieldMembership hr.1.pos m)
theorem relIndexNePow (addBound : 3 < r) (hu : ∀ α ∈ subfieldInProof_2 D r 3, matrixInProof_6 α ∈ subgroupInProof_4 D) (j : ℕ) : (subgroupSubgroupCarrier_2 D (3 * r ^ j)).relIndex (subgroupSubgroupCarrier_2 D 3) ≠ 0 ∧
    ∀ α ∈ subgroupSubgroupCarrier D r, ∃ i, ∀ γ ∈ subgroupSubgroupCarrier_2 D (3 * r ^ i), α⁻¹ * γ * α ∈ subgroupSubgroupCarrier_2 D (3 * r ^ j) := by
  refine ⟨?_, fun α m => ?_⟩
  · let ψ : D.subMembership 3 →* SubgroupCarrier D := ⟨⟨fun γ => ⟨_, idealIdentityMemSubgroup hu γ.2⟩, Subtype.ext idealIdentityEqOne⟩, fun _ _ => Subtype.ext (idealIdentityIdentity_2 _ _)⟩
    have : NeZero (3 * r ^ j) := ⟨(mul_pos three_pos (pow_pos hr.1.pos j)).ne'⟩
    rw [show subgroupSubgroupCarrier_2 D 3 = Subgroup.map ψ ⊤ from Subgroup.ext fun g => ⟨fun ⟨γ, a, e⟩ => ⟨⟨γ, a⟩, trivial, Subtype.ext e.symm⟩,
      fun ⟨γ, _, e⟩ => ⟨γ, γ.2, (congrArg Subtype.val e).symm⟩⟩, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine (Subgroup.finiteIndex_of_le (H := ((Units.map (adjoinEqA (ZMod (3 * r ^ j))).toMonoidHom).comp (D.subMembership 3).subtype).ker)
      (K := (subgroupSubgroupCarrier_2 D (3 * r ^ j)).comap ψ) fun γ e => ⟨γ, ((canonicalHeights D _).1 _).2 ⟨(((canonicalHeights D 3).1 _).1 γ.2).1, fun p q => ?_⟩, rfl⟩).index_ne_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ ((map_sub (adjoinEqA (ZMod (3 * r ^ j))) γ.1.1 1).trans
      (sub_eq_zero.2 ((congrArg Units.val e).trans (map_one _).symm))) p q)
  obtain ⟨a, -, a2, a3⟩ := matrixIffSubMembership hu
  obtain ⟨δ, rfl⟩ : ∃ δ : subgroupSubgroupCarrier D r, δ.1 = α := ⟨⟨α, m⟩, rfl⟩
  refine (evalEqZero_8 (l := r) (‖idealEqFinrank ℚ_[r] (a δ⁻¹)‖ * ‖idealEqFinrank ℚ_[r] (a δ)‖) (pow_pos (tendstoGtAtTop (l := r)) j)).exists.imp fun i l γ g => ?_
  obtain ⟨ε, rfl⟩ : ∃ ε : subgroupSubgroupCarrier D r, ε.1 = γ := ⟨⟨γ, subringInProof_39 (dvd_mul_right _ _) g⟩, rfl⟩
  obtain ⟨γ', b, e⟩ := (a3 _ ε).1 g
  refine (a3 _ (δ⁻¹ * ε * δ)).2 (subMembershipPos addBound ((a2 _).2 ⟨_, rfl⟩) (lt_of_le_of_lt (show ‖idealEqFinrank ℚ_[r] _ - 1‖ ≤ _ from ?_) l))
  have k : idealEqFinrank ℚ_[r] (a δ⁻¹) * idealEqFinrank ℚ_[r] (a δ) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  replace b : ‖idealEqFinrank ℚ_[r] (a ε) - 1‖ ≤ _ := e ▸ canonicalHeights_37 b
  rw [map_mul, map_mul, map_mul, map_mul, mul_left_comm, ← mul_assoc]
  generalize idealEqFinrank ℚ_[r] (a δ⁻¹) = X, idealEqFinrank ℚ_[r] (a ε) = Y, idealEqFinrank ℚ_[r] (a δ) = W at k b ⊢
  rw [show X * Y * W - 1 = X * (Y - 1) * W by rw [mul_sub, sub_mul, mul_one, k]]
  exact norm_mul_le_of_le (norm_mul_le_of_le le_rfl b) le_rfl

instance : SecondCountableTopology (SubgroupCarrier D) :=
  have : SecondCountableTopology (FlipCondition D.n ℝ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℝ))
  inferInstance
variable [MeasurableSpace (SubgroupCarrier D)] [BorelSpace (SubgroupCarrier D)] (ν : Measure (SubgroupCarrier D)) [ν.IsHaarMeasure]
omit hr in
theorem framePre {N} (h : matrixInProof_2 (D.summableGtExp y) N) {B U : Set (SubgroupCarrier D)} {M R : ℕ} (M0 : 0 < M) (b : ∀ g ∈ B, submoduleInProof_28 (D.summableGtExp y) R g.1 ∧ submoduleInProof_28 (D.summableGtExp y) R g⁻¹.1)
    (u : ∀ g, N (g.1 - 1) ≤ D.n ^ 2 * R * (D.n ^ 2 * (M : ℝ)⁻¹) → g ∈ U) : ν B ≤ (((2 * (M * R) + 1) ^ D.n) ^ D.n : ℕ) * ν U := by
  obtain ⟨s, f, c, f1, f2⟩ := h.cell M R M0
  rw [← c, ← nsmul_eq_mul]
  refine (measure_mono (t := ⋃ a ∈ s, {g ∈ B | f g.1 = a}) fun g m => Set.mem_iUnion₂.2 ⟨_, (f1 _ (b g m).1).1, m, rfl⟩).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_))
  obtain e | ⟨g, m, rfl⟩ := Set.eq_empty_or_nonempty {g ∈ B | f g.1 = a}
  · simp [e]
  refine (measure_mono (t := (g⁻¹ * ·) ⁻¹' U) fun k w => u (g⁻¹ * k) ?_).trans_eq (measure_preimage_mul ν g⁻¹ U)
  rw [show (g⁻¹ * k).1 - 1 = g⁻¹.1 * (k.1 - g.1) from (congrArg _ (congrArg Subtype.val (inv_mul_cancel g)).symm).trans (mul_sub _ _ _).symm]
  exact (h.mul _ _).trans (mul_le_mul (f1 _ (b g m).2).2 (f2 _ _ w.2) (h.nn _) (by positivity))
theorem isFundamentalDomainLePow (hu : ∀ α ∈ subfieldInProof_2 D r 3, matrixInProof_6 α ∈ subgroupInProof_4 D) (hy : y ∈ D.X) [DiscreteTopology (subgroupSubgroupCarrier_2 D 3)] {c V : ℕ} {p : ℕ → MatrixMvPolynomialCondition D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ i, 0 < m i ∧ submoduleResidueField D 1 (arithmeticAction γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, submoduleResidueField D 1 y (p i) → m i ≤ {γ ∈ D.subMembership 3 | submoduleResidueField D c (arithmeticAction γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) :
    ∃ F, IsFundamentalDomain (subgroupSubgroupCarrier_2 D 3) F ν ∧ ν F ≤ ν {g | derivLogDeriv D y (g.1 *ᵥ y) ≤ c ^ 2} * V := by
  have cd : ∀ x, Continuous fun g : SubgroupCarrier D => derivLogDeriv D x (g.1 *ᵥ y) := fun x =>
    have := ((continuous_subtype_val (p := (· ∈ subgroupInProof_4 D))).matrix_mulVec (continuous_const (y := y))).sub (continuous_const (y := x))
    this.dotProduct (continuous_const.matrix_mulVec this)
  refine (impIndicator _ ν _).imp fun F h => ⟨h.1, (h.2 (fun i => {g | submoduleResidueField D 1 (g.1 *ᵥ y) (p i)}) (fun i => {g | 0 < m i ∧ derivLogDeriv D (p i) (g.1 *ᵥ y) ≤ c ^ 2})
    m (fun i => (MeasurableSet.const _).inter (isClosed_le (cd _) continuous_const).measurableSet) (fun g => ?_) fun i g b => ?_).trans ?_⟩
  · obtain ⟨γ, a, i, b, d⟩ := v1 _ ((subgroupEquiv_2 g).2 y hy)
    exact ⟨⟨_, idealIdentityMemSubgroup hu a⟩, ⟨γ, a, rfl⟩, i, b, show submoduleResidueField D 1 ((idealIdentity ℝ γ * g.1) *ᵥ y) _ from mulVec_mulVec y _ g.1 ▸ d⟩
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    exact ((v2 i).2 _ b).trans (Function.Embedding.encard_le ⟨fun γ => ⟨⟨_, idealIdentityMemSubgroup hu γ.2.1⟩, ⟨γ, γ.2.1, rfl⟩, e,
      show derivLogDeriv D (p i) ((idealIdentity ℝ γ.1 * g.1) *ᵥ y) ≤ c ^ 2 by rw [← mulVec_mulVec]; exact γ.2.2.2⟩, fun a b e =>
        Subtype.ext (Units.ext (Matrix.map_injective (Int.cast_injective (α := ℝ)) (congrArg (·.1.1) e)))⟩)
  refine (ENNReal.tsum_le_tsum (g := fun i => ν {g | derivLogDeriv D y (g.1 *ᵥ y) ≤ c ^ 2} * ENNReal.ofReal (m i : ℝ)⁻¹) fun i => ?_).trans ?_
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    obtain ⟨v, -, k, -⟩ := ((gp.out D).2.2.2.2 y hy).2.2.1 _ (v2 i).1
    obtain ⟨g, k⟩ : ∃ g : SubgroupCarrier D, p i = g.1 *ᵥ y := ⟨⟨_, (gp.out D).2.1 v⟩, k⟩
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 e), ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← measure_preimage_mul ν g]
    exact ENNReal.div_le_div_right (measure_mono fun a b => by
      have : derivLogDeriv D (p i) ((g.1 * a.1) *ᵥ y) ≤ c ^ 2 := b.2
      rwa [k, ← mulVec_mulVec, arithmeticActionIdentity_37] at this) _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  exact mul_le_mul_right (iSup_le fun s => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (v3 s)) _

end PureShimura.InvariantKernel.M
