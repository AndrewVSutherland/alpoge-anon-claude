module

public import P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate
public import P.Framework.TensorValuations.LabelSpaceGeometry.EvalLePow

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.AddSmulMemDistAddLeftTheory

variable {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (c : EuclideanPlane)

noncomputable def comapSubmodule_5 : TensorValuation EuclideanPlane := G.comapSubmodule fun p => ι (c + p)

noncomputable def existsBetweenMulPos (s : ℝ) : TensorValuation EuclideanPlane :=
  ((comapSubmodule_5 G ι c).comapSubmodule fun p => s • p).evalIff |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem comapSubmoduleIdentity_87 {s : ℝ} (hs : 0 < s) (x : LabelledTensor EuclideanPlane) :
    (existsBetweenMulPos G ι c s).val x = s⁻¹ * (comapSubmodule_5 G ι c).val (labelledTensor x.T fun v => s • x.y v) := by
  rw [existsBetweenMulPos, TensorValuation.evalIffEqMul_2, abs_of_pos hs]; rfl

theorem polynomialEqMul_2 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : LabelledTensor EuclideanPlane) :
    (existsBetweenMulPos G ι c s).val (labelledTensor x.T fun v => t • x.y v) = t * (existsBetweenMulPos G ι c (s * t)).val x := by
  simp only [comapSubmoduleIdentity_87 G ι c hs, comapSubmoduleIdentity_87 G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set EuclideanPlane}

theorem yMembership_5 (hc : H ∈ 𝓝 c) (p : EuclideanPlane) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ => c + s • p).tendsto' 0 c (by simp) hc

theorem comapSubmoduleBound_10 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabelledTensor EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (existsBetweenMulPos G ι c r).val x ≤ (comapSubmodule_5 G ι c).val x := by
  have hd : ∀ v, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb => by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Set.Ioc_subset_Icc_self hr
  have h := G.evalLePow x.T (fun v => ι (c + (0 : ℝ) • x.y v)) (fun v => ι (c + (1 : ℝ) • x.y v))
    (fun v => ι (c + r • x.y v)) hr' fun v => by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  rw [G.const x.T (fun v => ι (c + (0 : ℝ) • x.y v)) fun _ _ => by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [comapSubmoduleIdentity_87 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

theorem tendstoGt_33 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabelledTensor EuclideanPlane) : ∃ a, Tendsto (fun s => (existsBetweenMulPos G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v => yMembership_5 hc (x.y v))
  have mono : MonotoneOn (fun s => (existsBetweenMulPos G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst => by
    have := comapSubmoduleBound_10 G hH (mem_of_mem_nhds hc) hι (labelledTensor x.T fun v => t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [polynomialEqMul_2 G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [comapSubmoduleIdentity_87 G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (existsBetweenMulPos G ι c s).valueNonneg_3 x⟩⟩

theorem distIdentity_142 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (p q : EuclideanPlane) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (existsBetweenMulPos G ι c s).d p q = dist p q := by
  filter_upwards [yMembership_5 hc p, yMembership_5 hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [existsBetweenMulPos, TensorValuation.evalIffEqMul, comapSubmodule_5, TensorValuation.comapSubmoduleIdentity_4, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem eqOrLtZeroMul (F : Flat)
    (h : ∀ x, Tendsto (fun s => (existsBetweenMulPos G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.IsPositivelyHomogeneous := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.const x.T _ fun _ _ => by simp
  have hst : Tendsto (· * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ => s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (labelledTensor x.T fun v => t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (polynomialEqMul_2 G ι c hs ht x).symm

theorem comapSubmoduleBound_5 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.IsPositivelyHomogeneous ∧ (∀ O, G.distLeAdd O → F.distLeAdd O) ∧
      ∀ x : LabelledTensor EuclideanPlane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (comapSubmodule_5 G ι c).val x := by
  choose f hf using tendstoGt_33 G hH hc hι
  obtain ⟨F, rfl, hF⟩ := TensorValuation.existsTendstoNhdsUniqueTendstoConst (existsBetweenMulPos G ι c) f hf
  have hDistIdentity : ∀ p q, F.d p q = dist p q := fun p q => tendsto_nhds_unique (TensorValuation.tendstoGt_3 hf p q)
    (tendsto_const_nhds.congr' ((distIdentity_142 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, hDistIdentity⟩, eqOrLtZeroMul G ⟨F, hDistIdentity⟩ hf,
    fun O hO => hF O (.of_forall fun s =>
      TensorValuation.distLeAdd.evalIff (TensorValuation.distLeAdd.comapSubmodule (TensorValuation.distLeAdd.comapSubmodule hO _) _) _ _),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact comapSubmoduleBound_10 G hH (mem_of_mem_nhds hc) hι x hx hr

end ArithmeticProofFramework.AddSmulMemDistAddLeftTheory
