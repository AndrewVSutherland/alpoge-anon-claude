import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces.Hodge
namespace SubmoduleCondition_9
variable {n : ℕ}
def submoduleInProof_26 (Y : Matrix (Fin n) (Fin n) ℂ) : addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n := ∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : addSubmonoidInProof n) ∘ₗ (pderiv i : Derivation ℂ (addSubmonoidInProof n) (addSubmonoidInProof n)).toLinearMap)
theorem submoduleEqPderiv (Y : Matrix (Fin n) (Fin n) ℂ) (G : addSubmonoidInProof n) : submoduleInProof_26 Y G = ∑ i, ∑ j, Y i j • (X j * pderiv i G) := by
  simp [submoduleInProof_26, LinearMap.sum_apply]
theorem submoduleIdentity_254 (Y Z : Matrix (Fin n) (Fin n) ℂ) (m : ℂ) (G : addSubmonoidInProof n) : submoduleInProof_26 (Y + m • Z) G = submoduleInProof_26 Y G + m • submoduleInProof_26 Z G := by
  simp only [submoduleEqPderiv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem submoduleMemTangent (Y : Matrix (Fin n) (Fin n) ℂ) (G : addSubmonoidInProof n) : submoduleInProof_26 Y G ∈ tangentImpl G := by
  rw [submoduleEqPderiv]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
theorem submoduleEqZero_22 {G ξ : addSubmonoidInProof n} (h : ξ ∈ tangentImpl G) : ∃ Y, ξ + submoduleInProof_26 Y G = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (neg_mem h)
  refine ⟨Matrix.of fun i j => c (j, i), ?_⟩
  rw [submoduleEqPderiv, Finset.sum_comm, add_eq_zero_iff_neg_eq, ← hc, Fintype.sum_prod_type]
  rfl
theorem submoduleIsHomogeneous {d : ℕ} (hd : 1 ≤ d) (Y : Matrix (Fin n) (Fin n) ℂ) {G : addSubmonoidInProof n} (h : G.IsHomogeneous d) : (submoduleInProof_26 Y G).IsHomogeneous d := by
  rw [submoduleEqPderiv, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have := (isHomogeneous_X ℂ j).mul (h.pderiv (i := i))
  rwa [Nat.add_sub_cancel' hd] at this
theorem tendstoGtCoeff {T I : Type} {l : Filter T} (s : Finset I) (v : I → addSubmonoidInProof n) {a : T → I → ℂ} {b : I → ℂ} (h : ∀ α, Tendsto (a · α) l (𝓝 (b α))) (β : Fin n →₀ ℕ) :
    Tendsto (fun t => (∑ α ∈ s, a t α • v α).coeff β) l (𝓝 ((∑ α ∈ s, b α • v α).coeff β)) := by
  show Tendsto (fun t => lcoeff ℂ β (∑ α ∈ s, a t α • v α)) l (𝓝 (lcoeff ℂ β (∑ α ∈ s, b α • v α)))
  simp only [map_sum, map_smul, smul_eq_mul]
  exact tendsto_finset_sum _ fun α _ => (h α).mul_const _
end SubmoduleCondition_9
open SubmoduleCondition_9 in
theorem liftInProof_17 : AddSubmonoidCoeffCondition → AddSubmonoidIsFormCondition_3 → Lift := by
  intro sl arrGt n d r c θ F hd hm hF
  obtain ⟨s1, ⟨s, hs, ex⟩, s3Impl, -⟩ := sl n d
  obtain ⟨δ, δ0, ε, -, op⟩ := arrGt n d F hd hF
  have z0 : ∀ G : addSubmonoidInProof n, 0 ≤ size G := fun G => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hc
  have key : ∀ k : ℕ, ∃ G ξ : addSubmonoidInProof n, G.IsHomogeneous d ∧ ξ.IsHomogeneous d ∧ size (G - F) ≤ 1 / (k + 1 : ℝ) ∧ size ξ ≤ 2 ∧ ‖θ G ξ‖ ≤ 1 / (k + 1 : ℝ) ∧ ∀ Y, 1 ≤ size (ξ + submoduleInProof_26 Y G) := fun k => by
    have mvPolynomialInProof : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨G, ξ, hG, hδ, hξ, hY⟩ : ∃ G ξ : addSubmonoidInProof n, G.IsHomogeneous d ∧ size (G - F) < min δ (1 / (k + 1 : ℝ)) ∧ ξ.IsHomogeneous d ∧ ∀ Y, (k + 1 : ℝ) * ‖θ G ξ‖ < size (ξ + submoduleInProof_26 Y G) := by
      by_contra hn
      refine hc ⟨min δ (1 / (k + 1 : ℝ)), lt_min δ0 (by positivity), k + 1, mvPolynomialInProof.le, fun G ξ a b e => ?_⟩
      by_contra hy
      exact hn ⟨G, ξ, a, b, e, fun Y => not_le.1 fun h => hy ⟨Y, by rwa [submoduleEqPderiv] at h⟩⟩
    have subgroupInProof_16 : IsFormImpl d G := by
      have := (op (G - F) (hG.sub hF.1) (hδ.trans_le (min_le_left _ _))).1
      rwa [add_sub_cancel] at this
    have t0 : 0 < ‖θ G ξ‖ := norm_pos_iff.2 fun h => by
      obtain ⟨Y, e⟩ := submoduleEqZero_22 ((hm.ker G ξ subgroupInProof_16 hξ).1 h)
      have := hY Y
      rw [e, h, norm_zero, mul_zero] at this
      simp [size] at this
    obtain ⟨m, hm1, hm2Impl, Y₀, hMBound⟩ : ∃ m : ℝ, (k + 1 : ℝ) * ‖θ G ξ‖ ≤ m ∧ (∀ Y, m ≤ size (ξ + submoduleInProof_26 Y G)) ∧ ∃ Y, size (ξ + submoduleInProof_26 Y G) < 2 * m := by
      have a := le_ciInf fun Y => (hY Y).le
      refine ⟨_, a, fun Y => ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => z0 _⟩ Y, exists_lt_of_ciInf_lt ?_⟩
      linarith [mul_pos mvPolynomialInProof t0]
    have m0 : 0 < m := (mul_pos mvPolynomialInProof t0).trans_le hm1
    have matrixInProof_8 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 m0.ne'
    have nm : ‖(m : ℂ)⁻¹‖ = m⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg m0.le]
    refine ⟨G, (m : ℂ)⁻¹ • (ξ + submoduleInProof_26 Y₀ G), hG, (mem_homogeneousSubmodule _ _).1 (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hξ.add (submoduleIsHomogeneous hd Y₀ hG)))),
      (hδ.trans_le (min_le_right _ _)).le, ?_, ?_, fun Y => ?_⟩
    · rw [(s1 _ 0 _ 0).2.2, nm, inv_mul_le_iff₀ m0]; linarith
    · rw [map_smul, map_add, (hm.ker G _ subgroupInProof_16 (submoduleIsHomogeneous hd Y₀ hG)).2 (submoduleMemTangent Y₀ G), add_zero, norm_smul, nm, inv_mul_le_iff₀ m0, mul_one_div, le_div_iff₀ mvPolynomialInProof]
      linarith
    · have e : (m : ℂ)⁻¹ • (ξ + submoduleInProof_26 Y₀ G) + submoduleInProof_26 Y G = (m : ℂ)⁻¹ • (ξ + submoduleInProof_26 (Y₀ + (m : ℂ) • Y) G) := by
        rw [submoduleIdentity_254, ← add_assoc, smul_add _ (ξ + _), inv_smul_smul₀ matrixInProof_8]
      rw [e, (s1 _ 0 _ 0).2.2, nm, le_inv_mul_iff₀ m0, mul_one]
      exact hm2Impl _
  choose G ξ hG hξ h1 h2 h3 h4 using key
  let U := hyperfilter ℕ
  have t0 : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have analyticAtId : IsHomogeneousTendstoCondition d U G F := (s3Impl ℕ U G F hF.1 (.of_forall hG)).2 (squeeze_zero (fun _ => z0 _) h1 t0)
  choose b _ hb using fun α => (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map fun k => (ξ k).coeff α)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 ((s1 (ξ k) 0 0 α).1.trans (h2 k)))))
  have hMonomialEqMemHomogeneousSubmodule : IsHomogeneousTendstoCondition d U ξ (∑ α ∈ s, b α • monomial α (1 : ℂ)) := ⟨(mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (hs α hα)), .of_forall hξ,
    fun β => (tendstoGtCoeff s (fun α => monomial α (1 : ℂ)) (a := fun k α => (ξ k).coeff α) hb β).congr fun k => by rw [← (ex _ (hξ k)).1]⟩
  generalize (∑ α ∈ s, b α • monomial α (1 : ℂ) : addSubmonoidInProof n) = η at hMonomialEqMemHomogeneousSubmodule
  have e0 : θ F η = 0 := by
    have a := (hm.cont ℕ U G ξ ξ F η η hF.2 analyticAtId hMonomialEqMemHomogeneousSubmodule hMonomialEqMemHomogeneousSubmodule).norm
    have a2 : Tendsto (fun k => ‖θ (G k) (ξ k)‖) U (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) h3 t0
    have a3 := le_of_tendsto_of_tendsto' a (a2.mul a2) fun k => norm_inner_le_norm _ _
    rw [mul_zero, norm_le_zero_iff] at a3
    exact inner_self_eq_zero.1 a3
  obtain ⟨Y, hY⟩ := submoduleEqZero_22 ((hm.ker F η hF hMonomialEqMemHomogeneousSubmodule.1).1 e0)
  have hh : ∀ k, (ξ k + submoduleInProof_26 Y (G k)).IsHomogeneous d := fun k => (hξ k).add (submoduleIsHomogeneous hd Y (hG k))
  have normEqCastGt : ∀ H : addSubmonoidInProof n, H.IsHomogeneous d → ∑ α ∈ s, H.coeff α • submoduleInProof_26 Y (monomial α (1 : ℂ)) = submoduleInProof_26 Y H := fun H h => by
    conv_rhs => rw [(ex H h).1]
    simp only [map_sum, map_smul]
  have tendstoGtAtTop_2 := (s3Impl ℕ U (fun k => ξ k + submoduleInProof_26 Y (G k)) 0 (isHomogeneous_zero _ _ _) (.of_forall hh)).1 ⟨isHomogeneous_zero _ _ _, .of_forall hh, fun β => by
    have a := tendstoGtCoeff s (fun α => submoduleInProof_26 Y (monomial α (1 : ℂ))) (a := fun k α => (G k).coeff α) analyticAtId.2.2 β
    simp only [normEqCastGt F hF.1, normEqCastGt _ (hG _)] at a
    rw [← hY]
    show Tendsto (fun k => lcoeff ℂ β (ξ k + submoduleInProof_26 Y (G k))) _ (𝓝 (lcoeff ℂ β (η + submoduleInProof_26 Y F)))
    simp only [map_add]
    exact (hMonomialEqMemHomogeneousSubmodule.2.2 β).add a⟩
  simp only [sub_zero] at tendstoGtAtTop_2
  exact absurd (ge_of_tendsto' tendstoGtAtTop_2 fun k => h4 k Y) (by norm_num)
end SmoothHypersurfaces.Hodge
