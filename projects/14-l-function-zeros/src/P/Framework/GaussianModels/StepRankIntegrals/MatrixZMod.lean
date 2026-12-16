module
public import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem toRealAddMem (φ : ℝ) : T.scale φ (T.o.pow ι) ∈ T.C ι := T.scale_mem_C φ _ hSSIdentityMem

theorem addIdentity_61 (s t : ℝ) : T.scale s (T.scale t (T.o.pow ι)) = T.scale (s + t) (T.o.pow ι) :=
  (singleEqMul s t hSSIdentityMem).symm

theorem relEqENNReal_13 {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← relEqENNReal (-φ) hSSIdentityMem (toRealAddMem φ), addIdentity_61, neg_add_cancel, sIdentity hSSIdentityMem,
    show T.scale (-φ) (T.o.pow ι) = _ from T.scale_eq_shift_neg (-φ) ⟨_, T.pow_mem ι⟩, neg_neg]; exact (T.pow_le_shift_and_rel_eq φ ι h).2

theorem relLeENNReal_7 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.relBound_3 ho _).trans (relEqENNReal_13 h).le

theorem relDistinct_2 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (relLeENNReal_7 ho h)

theorem eNNRealIdentity_3 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.normLeN S φ) = T.rel S (T.scale φ (T.o.pow ι)) :=
  ENNReal.ofReal_toReal (relDistinct_2 ho h)

theorem valueNonneg_34 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.normLeN S φ := ENNReal.toReal_nonneg

theorem eNNRealToRealMonoLe (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relDistinct_2 ho h) (T.relBound_3 le _)

private theorem relBound_76 (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.rel_inf S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.rel_inf]; congr 1
  exact T.relIdentity_3 (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))

theorem relIdentity_18 (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.scale φ (T.o.pow ι)) = T.rel S (T.subInProof φ B) + T.rel B (T.scale φ (T.o.pow ι)) := by
  rw [relBound_76 S (le_sup_right : T.scale φ (T.o.pow ι) ≤ T.subInProof φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.relIdentity_9 inf_le_left]

def evalEqZero_2 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.scale φ (T.o.pow ι)) (T.scale (φ + ϑ) (T.o.pow ι))

theorem relIdentity_72 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.scale (φ + ϑ) (T.o.pow ι)) = T.rel S (T.scale φ (T.o.pow ι)) + evalEqZero_2 S φ ϑ :=
  relBound_76 S (subAddCancelSubNonnegLe (le_add_of_nonneg_right h) hSSIdentityMem)

theorem eNNRealBound_29 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : evalEqZero_2 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold evalEqZero_2; refine (T.relBound_3 inf_le_right _).trans (le_of_eq ?_)
  rw [← addIdentity_61, relEqENNReal φ hSSIdentityMem (toRealAddMem ϑ), relEqENNReal_13 h]

theorem neTopOfLeNeTopENNRealNe (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : evalEqZero_2 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eNNRealBound_29 S φ h)

theorem addEqToReal (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hValuePos_4 : 0 ≤ ϑ) :
    T.normLeN S (φ + ϑ) - T.normLeN S φ = (evalEqZero_2 S φ ϑ).toReal := by
  unfold ClosedSubmoduleSystem.normLeN
  rw [relIdentity_72 S φ hValuePos_4, ENNReal.toReal_add (relDistinct_2 ho hφ) (neTopOfLeNeTopENNRealNe S φ hValuePos_4), add_sub_cancel_left]

theorem addBound_363 (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : evalEqZero_2 S φ ϑ ≤ evalEqZero_2 S (δ + φ) ϑ := by
  unfold evalEqZero_2
  rw [← relEqENNReal δ ((T.C ι).inf_mem hS (toRealAddMem φ)) (toRealAddMem _), addIdentity_61, infMemHSEq δ hS (toRealAddMem φ),
    addIdentity_61, ← add_assoc]; exact T.relBound_3 (inf_le_inf_right _ (T.scale_le δ hδ S hS)) _

theorem subringIdentity_4 (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    evalEqZero_2 S φ ϑ = T.rel (T.o.pow ι ⊓ T.scale (-φ) S) (T.scale ϑ (T.o.pow ι)) := by
  unfold evalEqZero_2
  rw [← relEqENNReal (-φ) ((T.C ι).inf_mem hS (toRealAddMem φ)) (toRealAddMem _), infMemHSEq (-φ) hS (toRealAddMem φ),
    addIdentity_61, addIdentity_61, neg_add_cancel, neg_add_cancel_left, sIdentity hSSIdentityMem, inf_comm]

private theorem cardNonneg_10 (ho : S ≤ T.o.pow ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ T.normLeN S y - T.normLeN S x ∧ T.normLeN S y - T.normLeN S x ≤ (y - x) * Fintype.card ι := by
  have e := addEqToReal ho hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hxy) (Nat.cast_nonneg _))
    (eNNRealBound_29 S x (sub_nonneg.2 hxy))⟩

theorem continuousOnIci (ho : S ≤ T.o.pow ι) : ContinuousOn (T.normLeN S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  rcases le_total x y with h | h
  · have := cardNonneg_10 ho hx h; rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := cardNonneg_10 ho hy h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg this.1]
    linarith [this.2]

theorem convexOnIci (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.normLeN S) :=
  convexOnIci_2 (continuousOnIci ho) fun c h h₀ h₁ => by
  have e₁ := addEqToReal ho h₁ h₀
  have e₂ := addEqToReal ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := addBound_363 hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (neTopOfLeNeTopENNRealNe S c h₀) m]

theorem tendstoGtAtTop_47 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => evalEqZero_2 S φ t) atTop (𝓝 (T.rel S (T.scale t S))) := by
  refine ((tendstoGtRel_2 hS (T.scale_mem_C t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := relIdentity_18 (T.scale_le t ht S hS) (φ + t)
  rw [relIdentity_72 S φ ht, add_comm φ t, ← addIdentity_61, relEqENNReal t hS (toRealAddMem φ)] at e
  show T.rel (T.subInProof (φ + t) S) (T.subInProof (φ + t) (T.scale t S)) = _
  rw [(ENNReal.add_right_inj (relDistinct_2 ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [ClosedSubmoduleSystem.subInProof]; rw [sup_comm S, T.relIdentity_9 le_sup_right]

private theorem relBound_83 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    evalEqZero_2 S φ t ≤ T.rel S (T.scale t S) :=
  ge_of_tendsto ((tendstoGtAtTop_47 hS ho ht).comp (tendsto_atTop_add_const_right _ φ tendsto_id))
    ((eventually_ge_atTop 0).mono fun _ hδ => addBound_363 hS φ t hδ)

theorem relDistinct_27 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendstoGtAtTop_47 hS ho ht) fun φ => eNNRealBound_29 S φ ht)

variable (T) in
def matrixZMod (S : T.Sub ι) : ℝ := (T.rel S (T.scale 1 S)).toReal

theorem matrixZModNonneg (S : T.Sub ι) : 0 ≤ matrixZMod T S := ENNReal.toReal_nonneg

theorem relEqENNReal_23 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * matrixZMod T S) := by
  have add : ∀ a b, 0 ≤ a → 0 ≤ b → T.rel S (T.scale (a + b) S) = T.rel S (T.scale a S) + T.rel S (T.scale b S) :=
    fun a b ha hb => by
      rw [singleEqMul a b hS, T.rel_add ((monotoneInProof a (T.scale_mem_C b S hS) hS).2 (T.scale_le b hb S hS)) (T.scale_le a ha S hS),
        relEqENNReal a hS (T.scale_mem_C b S hS)]
  have := mulIdentity_277 (l := fun a => (T.rel S (T.scale a S)).toReal) (fun a b ha hb => by
    simp only [add a b ha hb, ENNReal.toReal_add (relDistinct_27 hS ho ha) (relDistinct_27 hS ho hb)])
    (fun _ _ => ENNReal.toReal_nonneg) ht
  rw [← ENNReal.ofReal_toReal (relDistinct_27 hS ho ht)]; exact congrArg ENNReal.ofReal this

theorem tendstoGtAtTop_60 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.normLeN S (φ + t) - T.normLeN S φ) atTop (𝓝 (t * matrixZMod T S)) := by
  have h := (ENNReal.tendsto_toReal (relDistinct_27 hS ho ht)).comp (tendstoGtAtTop_47 hS ho ht)
  rw [relEqENNReal_23 hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (matrixZModNonneg S))] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (addEqToReal ho hφ ht).symm)

theorem tendstoGtAtTop_43 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.normLeN S φ / φ) atTop (𝓝 (matrixZMod T S)) := by
  refine tendstoGtAtTop_28 (convexOnIci hS ho) (valueNonneg_34 S) (fun x hx => ?_)
    (by simpa only [one_mul] using tendstoGtAtTop_60 hS ho zero_le_one)
  have z : T.normLeN S 0 = 0 := by rw [ClosedSubmoduleSystem.normLeN, sIdentity hSSIdentityMem, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  have e := addEqToReal ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← ENNReal.toReal_ofReal (mul_nonneg hx (matrixZModNonneg S)), ← relEqENNReal_23 hS ho hx]
  exact ENNReal.toReal_mono (relDistinct_27 hS ho hx) (relBound_83 hS ho hx 0)

theorem matrixZModBound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : matrixZMod T S ≤ matrixZMod T S' :=
  le_of_tendsto_of_tendsto (tendstoGtAtTop_43 hS (le.trans ho)) (tendstoGtAtTop_43 hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (eNNRealToRealMonoLe ho le hφ.le) hφ.le)

theorem matrixZModIdentity_15 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    matrixZMod T (S ⊔ S') + matrixZMod T (S ⊓ S') = matrixZMod T S + matrixZMod T S' := by
  have e := T.relIdentity_5 (T.scale_le 1 zero_le_one S hS) (T.scale_le 1 zero_le_one S' hS')
  rw [← supMemHSEq 1 hS hS', ← infMemHSEq 1 hS hS'] at e
  unfold matrixZMod
  rw [← ENNReal.toReal_add (relDistinct_27 ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (relDistinct_27 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (relDistinct_27 hS ho zero_le_one) (relDistinct_27 hS' ho' zero_le_one)]

theorem monoIdentityLe (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (SubmoduleSystem.Sub.monoIdentity g ho).trans (SubmoduleSystem.Sub.arithmeticActionSumMemLe g _)

theorem submoduleSystemMembership_3 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ SubmoduleSystem.Sub.comap g ⊥ ∈ T.C ι :=
  T.inf_comap_mem_C g S hS ⊥ (T.bot_mem' κ)

theorem matrixZModIdentity_17 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    matrixZMod T S = matrixZMod T (S.map g) + matrixZMod T (S ⊓ SubmoduleSystem.Sub.comap g ⊥) := by
  have k : T.rel (S ⊓ SubmoduleSystem.Sub.comap g ⊥) (T.scale 1 S) = T.rel (S ⊓ SubmoduleSystem.Sub.comap g ⊥) (T.scale 1 (S ⊓ SubmoduleSystem.Sub.comap g ⊥)) := by
    rw [comapSubmoduleIdentity_8 1 g hS (T.bot_mem' κ), subEqBot_4]
    exact T.relIdentity_3 (le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left))
  unfold matrixZMod
  rw [T.relIdentity_8 g (T.scale_le 1 zero_le_one S hS), ← mapMatrixEqUnits 1 g hS, k,
    ENNReal.toReal_add (relDistinct_27 (T.map_mem_C g S hS) (monoIdentityLe g ho) zero_le_one)
      (relDistinct_27 (submoduleSystemMembership_3 g hS) (inf_le_left.trans ho) zero_le_one)]

theorem relIdentity_17 (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t (T.o.pow ι)) = T.rel S (T.scale t S) := by rw [← T.rel_inf, h.2.2 t ht]

theorem matrixZModIdentity_12 (h : T.IsPure S) : T.localRank S = matrixZMod T S := by unfold matrixZMod ClosedSubmoduleSystem.localRank; rw [relIdentity_17 h zero_le_one]

theorem relEqENNReal_6 (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * T.localRank S) := by rw [relEqENNReal_23 h.1 h.2.1 ht, matrixZModIdentity_12 h]

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
