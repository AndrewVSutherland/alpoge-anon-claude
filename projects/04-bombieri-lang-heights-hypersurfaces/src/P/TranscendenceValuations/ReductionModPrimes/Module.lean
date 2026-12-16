import P.TranscendenceValuations.ReductionModPrimes.ValuationOver
import P.TranscendenceValuations.CartierOperators.LinMon
set_option autoImplicit false
noncomputable section
namespace UniformBoundedness.RelativeReductionModP
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule Finset
namespace addSubgroupLam
open ReductionModP.addSubgroupLam
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {W : ValuationSubring K} {a b : K} {f : ι → K}
def ρ (W : ValuationSubring K) : W →+* ValuationSubringOverCondition W := IsLocalRing.residue W
theorem submoduleIdentity_27 (h : a ∈ W) : submoduleInProof_2 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem submoduleIdentity_6 (h : a ∈ W) (h' : b ∈ W) : submoduleInProof_2 W (a * b) = submoduleInProof_2 W a * submoduleInProof_2 W b := by
  rw [submoduleIdentity_27 h, submoduleIdentity_27 h', submoduleIdentity_27 (mul_mem h h'), ← map_mul]; rfl
theorem submoduleEqW : submoduleInProof_2 W 1 = 1 := (submoduleIdentity_27 (one_mem W)).trans (map_one (ρ W))
theorem submoduleIdentity_13 (h : a ∈ W) (n : ℕ) : submoduleInProof_2 W (a ^ n) = submoduleInProof_2 W a ^ n := by rw [submoduleIdentity_27 h, submoduleIdentity_27 (pow_mem h n), ← map_pow]; rfl
theorem submoduleIdentity_18 (h : ∀ i, f i ∈ W) : submoduleInProof_2 W (∑ i, f i) = ∑ i, submoduleInProof_2 W (f i) := by
  rw [sum_congr rfl fun i _ => submoduleIdentity_27 (h i), ← map_sum, submoduleIdentity_27 (sum_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem submoduleIdentity_14 (h : ∀ i, f i ∈ W) : submoduleInProof_2 W (∏ i, f i) = ∏ i, submoduleInProof_2 W (f i) := by
  rw [prod_congr rfl fun i _ => submoduleIdentity_27 (h i), ← map_prod, submoduleIdentity_27 (prod_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem submoduleEqX (x : ValuationSubringOverCondition W) : ∃ a ∈ W, submoduleInProof_2 W a = x :=
  let ⟨a, e⟩ := IsLocalRing.residue_surjective (R := W) x
  ⟨a.1, a.2, (submoduleIdentity_27 a.2).trans e⟩
theorem submoduleEqSubring (h : ∀ i, f i ∈ W) (N : ℕ) : submoduleInProof_2 W '' subringInProof_41 f N = subringInProof_41 (submoduleInProof_2 W ∘ f) N := by
  rw [subringInProof_41, Set.image_image]
  exact Set.image_congr fun α _ => (submoduleIdentity_14 fun i => pow_mem (h i) _).trans (prod_congr rfl fun i _ => submoduleIdentity_13 (h i) _)
theorem finiteToSetEqTopIff [Algebra 𝕜 L] [subringPadicAlgCl 𝕜 L] [Algebra 𝕜 K] (φ : K →ₐ[𝕜] L) (f : ι → K)
    (h : ∀ a, φ a ∈ IntermediateField.adjoin 𝕜 (Set.range (φ ∘ f))) : subringPadicAlgCl 𝕜 K :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  { fg := ⟨(Set.finite_range f).toFinset, eq_top_iff.2 fun a _ => by
      obtain ⟨b, m, e⟩ := (IntermediateField.adjoin_map 𝕜 _ φ).ge (Set.range_comp φ f ▸ h a)
      rw [Set.Finite.coe_toFinset]
      exact φ.injective e ▸ m⟩
    reg := fun a g =>
      let ⟨q, e⟩ := IntermediateField.mem_bot.1 (subringPadicAlgCl.reg (φ a) (g.algHom φ))
      IntermediateField.mem_bot.2 ⟨q, φ.injective ((φ.commutes q).trans e)⟩ }
end addSubgroupLam
open addSubgroupLam ReductionModP.addSubgroupLam
theorem isIntegralToSubring (evalEqPow : ProConditionCharPCondition 𝕜) (indFinBasis : ProConditionFiniteDimensional 𝕜) : UniformBoundsGeneralPosition 𝕜 := by
  intro W R L σ _ _ _ _ _ z D s G I H fr s0 subgroupInProof_16 frameIsForm
  obtain ⟨K, _, _, _, _, y, fd, _, hy, hK⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K L) (_ : Algebra 𝕜 K) (_ : IsScalarTower 𝕜 K L)
      (y : σ → K), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ algebraMap K L ∘ y = z ∧ ∀ a, algebraMap K L a ∈ IntermediateField.adjoin 𝕜 (Set.range z) :=
    ⟨IntermediateField.adjoin 𝕜 (Set.range z), _, _, _, inferInstance, fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fr.fin, fr.sep, rfl, fun a => a.2⟩
  have := finiteToSetEqTopIff (IsScalarTower.toAlgHom 𝕜 K L) y (hy ▸ hK :)
  have := finiteToSetEqTopIff (Algebra.ofId 𝕜 L) (0 : σ → 𝕜) fun a => IntermediateField.algebraMap_mem _ a
  obtain ⟨n, m, m', du⟩ := evalIdentity_3 (k := K) (L := L)
  obtain ⟨U, fU, u1, primrecGtUnpair, wittVector, u4⟩ : ∃ U : Submodule 𝕜 L, U.FG ∧ G ≤ U ∧ (∀ r ∈ I, H r ≤ U) ∧ 1 ∈ U ∧ ∀ l, m l ∈ U ∧ m' l ∈ U :=
    ⟨G ⊔ I.sup H ⊔ span 𝕜 (insert 1 (Set.range m ∪ Set.range m')), (subgroupInProof_16.sup (fg_finset_sup I H fun r _ => frameIsForm r)).sup
      (fg_span (((Set.finite_range m).union (Set.finite_range m')).insert 1)), le_sup_of_le_left le_sup_left,
      fun r h => le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h)), mem_sup_right (subset_span (.inl rfl)),
      fun l => ⟨mem_sup_right (subset_span (.inr (.inl ⟨l, rfl⟩))), mem_sup_right (subset_span (.inr (.inr ⟨l, rfl⟩)))⟩⟩
  obtain ⟨d, e, d0, -, hd⟩ := den ((fU.mul (fU.mul fU)).map ((Algebra.linearMap K L ∘ₗ
    Algebra.trace K L).restrictScalars 𝕜)) (by rintro _ ⟨x, -, rfl⟩; exact hK _)
  refine ⟨(Q 𝕜 z (e * 3) * U).map (LinearMap.mulLeft 𝕜 (d⁻¹ ^ 3)), ((fg_span (subringInProof_176 _ _)).mul fU).map _, ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := evalEqPow W R 𝕜 L
  unfold ValuationCondition
  filter_upwards [a1, (evalEqPow W R K L).1, (indFinBasis W R K L).1 fd, a3 _ (subringInProof_176 z e), eventually_all.2 fun i => R.mem L (z i),
    eventually_all.2 fun i => (R.mem L (m i)).and (R.mem L (m' i)), R.mem L d, R.mem L d⁻¹,
    show {p | p.Prime} ∈ filterInProof from mem_inf_of_right (mem_principal_self _)]
    with p ⟨_, c1, c2⟩ ⟨⟨o⟩, c3Impl, _⟩ b1Impl b2Impl wz weightInProof wd weightInProof_8 hp o' C hC j r hr q g hg
  obtain ⟨b3Impl, b4Impl⟩ := @b1Impl o
  have : FiniteDimensional (ValuationSubringOverCondition (W K p)) (ValuationSubringOverCondition (W L p)) := Module.finite_of_finrank_pos (b3Impl ▸ Module.finrank_pos)
  have t0 : ∀ a ∈ W L p, algebraMap K L (Algebra.trace K L a) ∈ W L p ∧
      o.β (Algebra.trace _ _ (submoduleInProof_2 (W L p) a)) = submoduleInProof_2 _ (algebraMap K L (Algebra.trace K L a)) := fun a h =>
    ⟨o.boundedDegreeRename_2.1.ge (b4Impl a h).1, (congrArg o.β (b4Impl a h).2).trans (o.boundedDegreeRename_2.2 _)⟩
  have submoduleInProof_8 : ∀ {V : Submodule 𝕜 L} {x}, x ∈ V → submoduleInProof_2 _ x ∈ grpOver (W 𝕜 p) (W L p) V := fun h => subset_span ⟨_, h, rfl⟩
  have finsuppAntidiagIffDegree : ∀ {V : Submodule 𝕜 L}, V ≤ U → grpOver (W 𝕜 p) (W L p) V ≤ grpOver _ _ U := fun h => span_mono (Set.image_mono h)
  have := sMemEval (τ := o.β.toAddMonoidHom.comp (Algebra.trace (ValuationSubringOverCondition (W K p)) (ValuationSubringOverCondition (W L p))).toAddMonoidHom) (d := submoduleInProof_2 _ d) (e := e) hp hC.lin
    hC.mon hC.gen o.β.range (by
      rintro _ ⟨c, rfl⟩ x
      exact (congrArg o.β (map_smul (Algebra.trace _ _) c x)).trans (map_mul _ _ _))
    (fun x => (congrArg o.β (traceIdentity_19 hp x)).trans (map_pow _ _ _)) (fun x => ⟨_, rfl⟩) (fun i => ⟨_, (o.boundedDegreeRename_2.2 (y i)).trans (congrArg _ (congrFun hy i))⟩)
    (m := submoduleInProof_2 _ ∘ m) (m' := submoduleInProof_2 _ ∘ m') (fun x => by
      obtain ⟨x, h, rfl⟩ := submoduleEqX x
      have t := fun l => t0 _ (mul_mem (weightInProof l).1 h)
      refine ((congrArg _ (du x)).trans (submoduleIdentity_18 fun l => mul_mem (t l).1 (weightInProof l).2)).trans (sum_congr rfl fun l _ => ?_)
      rw [submoduleIdentity_6 (t l).1 (weightInProof l).2, ← (t l).2, submoduleIdentity_6 (weightInProof l).1 h]; rfl)
    (submoduleEqW (W := W L p) ▸ submoduleInProof_8 wittVector) (fun l => ⟨submoduleInProof_8 (u4 l).1, submoduleInProof_8 (u4 l).2⟩) (fun a h b h' c h'' => by
      obtain ⟨a, i, w, rfl⟩ := (a2 p U a).1 h
      obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
      obtain ⟨c, i'', w'', rfl⟩ := (a2 p U c).1 h''
      have t := t0 _ (mul_mem w (mul_mem w' w''))
      rw [← submoduleIdentity_6 w' w'', ← submoduleIdentity_6 w (mul_mem w' w''), Q, ← submoduleEqSubring wz, ← b2Impl.1]
      have := submoduleInProof_8 (hd (algebraMap K L (Algebra.trace K L (a * (b * c)))) ⟨_, mul_mem_mul i (mul_mem_mul i' i''), rfl⟩)
      rw [submoduleIdentity_6 wd t.1, ← t.2] at this
      exact this)
    (show j ≤ p by nlinarith) (mul_le_mul' (pow_le_pow_left' (finsuppAntidiagIffDegree u1) j) (finsuppAntidiagIffDegree (primrecGtUnpair r hr)) hg)
  obtain ⟨x, i, w, v⟩ := (a2 p (Q 𝕜 z (e * 3) * U) _).1 (mul_le.2 (fun a h b h' => by
    rw [Q, ← submoduleEqSubring wz] at h
    obtain ⟨a, i, w, rfl⟩ := (a2 p (Q 𝕜 z (e * 3)) a).1 (span_mono (Set.image_mono subset_span) h)
    obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
    exact submoduleIdentity_6 w w' ▸ submoduleInProof_8 (mul_mem_mul i i')) this)
  exact ⟨_, ⟨x, i, rfl⟩, (submoduleIdentity_6 (pow_mem weightInProof_8 3) w).trans (by
    rw [v, submoduleIdentity_13 weightInProof_8, ← mul_assoc, ← mul_pow, ← submoduleIdentity_6 weightInProof_8 wd, inv_mul_cancel₀ d0, submoduleEqW, one_pow, one_mul])⟩
end UniformBoundedness.RelativeReductionModP
