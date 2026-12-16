import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

noncomputable section
namespace ThetaFunctions
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma singleIdentity_9 (a b : ℝ) : eeImpl (a + b) = eeImpl a * eeImpl b := by
  unfold eeImpl; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma oneIdentity_19 : eeImpl 0 = 1 := by simp [eeImpl]

private lemma mulEqPow_22 (n : ℕ) (t : ℝ) : eeImpl (n * t) = eeImpl t ^ n := by
  unfold eeImpl; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma tEqN {t : ℝ} (h : eeImpl t = 1) : ∃ n : ℤ, t = n := by
  unfold eeImpl at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma subringIdentityIdentity_10 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    subringIdentity E (x + y) z = subringIdentity E x z + subringIdentity E y z := by
  simp [subringIdentity, add_dotProduct]

private lemma subringIdentityIdentity_15 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    subringIdentity E x (y + z) = subringIdentity E x y + subringIdentity E x z := by
  simp [subringIdentity, mulVec_add, dotProduct_add]

private lemma subringIdentityIdentity_113 (E : Matrix ι ι ℤ) (x z : ι → ℝ) : subringIdentity E (-x) z = -subringIdentity E x z := by
  simp [subringIdentity]

private lemma subringIdentityIdentity_9 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : subringIdentity E x y = -subringIdentity E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold subringIdentity
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma subringIdentityEqZero_3 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : subringIdentity E x x = 0 := by
  have := subringIdentityIdentity_9 hE x x; linarith

private lemma dualInProof_76 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [subringIdentityIdentity_10, hm, hn]; push_cast; ring⟩

private lemma dualInProof_75 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [subringIdentityIdentity_113, hm]; push_cast; ring⟩

private def residualByPow (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := eeImpl (subringIdentity E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma residualByPowEqSubringIdentity {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (residualByPow E W w).comp (residualByPow E W w') = eeImpl (subringIdentity E w' w) • (residualByPow E W w').comp (residualByPow E W w) := by
  ext F p
  simp only [residualByPow, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : eeImpl (subringIdentity E w p / 2) * eeImpl (subringIdentity E w' (p + w) / 2) =
      eeImpl (subringIdentity E w' w) * (eeImpl (subringIdentity E w' p / 2) * eeImpl (subringIdentity E w (p + w') / 2)) := by
    rw [← singleIdentity_9, ← singleIdentity_9, ← singleIdentity_9]
    congr 1
    rw [subringIdentityIdentity_15, subringIdentityIdentity_15, subringIdentityIdentity_9 hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma residualByPowEqLinearMap {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (residualByPow E W w).comp (residualByPow E W (-w)) = LinearMap.id := by
  ext F p
  simp only [residualByPow, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← singleIdentity_9, subringIdentityIdentity_113, subringIdentityIdentity_15, subringIdentityEqZero_3 hE]
  have : subringIdentity E w p / 2 + -(subringIdentity E w p + 0) / 2 = 0 := by ring
  rw [this, oneIdentity_19, one_mul]

private lemma residualByPowEqSubringIdentity_2 {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (hTr : ∀ y z (f : (ι → ℝ) → ℂ), subringInProof_7 E y (subringInProof_7 E z f) = eeImpl (subringIdentity E z y / 2) • subringInProof_7 E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    residualByPow E W w (fun x : W => subringInProof_7 E y θ x) = eeImpl (subringIdentity E y w / 2) • fun x : W => subringInProof_7 E (w + y) θ x := by
  funext p
  have h := congrFun (hTr w y θ) p
  simp only [residualByPow, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem submoduleMatrix_111 : submoduleMatrix_10 → matrixLeSubmodule := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ hDepPos_3
  have hTr := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => subringInProof_7 E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, hbsub, hbspanImpl, hElimIdentity_4⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => hbsub (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := hDepPos_3 (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (hElimIdentity_4.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← hbspanImpl, rank_span_set hElimIdentity_4]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, subringInProof_7, subringIdentity, eeImpl] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' hDistBound_9 hwInProof_2
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, residualByPow E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (residualByPow E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, residualByPowEqSubringIdentity_2 hTr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, dualInProof_76 hu y.2⟩, rfl⟩)
    exact hle hF
  have hdetImpl : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((residualByPow E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have hnuImpl : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact dualInProof_75 hu
    have h : ((residualByPow E W u).restrict (hmaps u hu)).comp ((residualByPow E W (-u)).restrict (hmaps (-u) hnuImpl))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (residualByPowEqLinearMap hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((residualByPow E W a).restrict (hmaps a hDistBound_9)).comp ((residualByPow E W a').restrict (hmaps a' hwInProof_2))
      = eeImpl (subringIdentity E w' w) • ((residualByPow E W a').restrict (hmaps a' hwInProof_2)).comp
        ((residualByPow E W a).restrict (hmaps a hDistBound_9)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (residualByPowEqSubringIdentity hE a a') F
  have hpowImpl : eeImpl (subringIdentity E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have hNeInProof := mul_ne_zero (hdetImpl a hDistBound_9) (hdetImpl a' hwInProof_2)
    refine mul_right_cancel₀ hNeInProof ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := tEqN ((mulEqPow_22 _ _).trans hpowImpl)
  refine ⟨-n, ?_⟩
  rw [subringIdentityIdentity_9 hE w w', mul_neg, hn]
  push_cast
  ring

end ThetaFunctions
