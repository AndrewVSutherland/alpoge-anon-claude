import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity.MetricBallTheory.TopologicalSpaceLinearIndependent.OpenFrameMemberRedData
open Hyperbolic (Space detIdentity)

private theorem addGt_15 {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f)
    (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData (fun x => f x + g x) :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private theorem hfMulApply {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f)
    (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData (fun x => f x * g x) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private theorem cGt_3 {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} (t : ℂ) :
    U.OpensDifferentiableAtToMulData (fun _ => t) :=
  fun _ _ _ => differentiableOn_const t

private theorem elimGt_7 {n : ℕ} {X ι : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, U.OpensDifferentiableAtToMulData (f i)) : U.OpensDifferentiableAtToMulData (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cGt_3 (U := U) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact addGt_15 (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableSpace {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (a : Space (n + 1)) :
    U.OpensDifferentiableAtToMulData (U.natDegreeIdentity a) := by
  intro O σ hσ
  have hd : Differentiable ℂ (fun ξ : Space (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) := by
    fun_prop
  refine hd.differentiableOn.congr fun ξ hξ => ?_
  simp only [Function.comp, SpaceMvPolynomialIsCoveringMapOnData.natDegreeIdentity, (hσ.2.2 ξ hξ).2]

private def gramEqDet {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) : ℂ := ∑ i, c i * W i x

private theorem elimGtUniv {n r : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.OpensDifferentiableAtToMulData (W i)) (c : Fin r → ℂ) : U.OpensDifferentiableAtToMulData (gramEqDet W c) :=
  elimGt_7 Finset.univ fun i _ => hfMulApply (cGt_3 (c i)) (hW i)

private theorem sumIdentity_53 {X ι : Type} {r : ℕ} (W : Fin r → X → ℂ) (s : Finset ι) (t : ι → ℂ)
    (v : ι → Fin r → ℂ) (x : X) : gramEqDet W (∑ j ∈ s, t j • v j) x = ∑ j ∈ s, t j * gramEqDet W (v j) x := by
  simp only [gramEqDet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem normLeSum_9 {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) :
    ‖gramEqDet W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * sNeMass W x := by
  have h1 : ‖gramEqDet W c x‖ ≤ ∑ i, ‖c i‖ * ‖W i x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖W i x‖)
  calc ‖gramEqDet W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ * ‖W i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private def submoduleInProof_607 {n r : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (W : Fin r → X → ℂ)
    (a : Space (n + 1)) (u : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {y | ∃ g, U.OpensDifferentiableAtToMulData g ∧ ∀ x ∈ U.Ω, gramEqDet W y x = U.natDegreeIdentity a x ^ u * g x}
  add_mem' := by
    rintro y y' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨fun x => g x + g' x, addGt_15 hg hg', fun x hx => ?_⟩
    have e : gramEqDet W (y + y') x = gramEqDet W y x + gramEqDet W y' x := by
      simp [gramEqDet, add_mul, Finset.sum_add_distrib]
    rw [e, h x hx, h' x hx]
    ring
  zero_mem' := ⟨fun _ => 0, cGt_3 0, fun x _ => by simp [gramEqDet]⟩
  smul_mem' := by
    rintro t y ⟨g, hg, h⟩
    refine ⟨fun x => t * g x, hfMulApply (cGt_3 t) hg, fun x hx => ?_⟩
    have e : gramEqDet W (t • y) x = t * gramEqDet W y x := by simp [gramEqDet, Finset.mul_sum, mul_assoc]
    rw [e, h x hx]
    ring

private theorem submoduleIffPow {n r : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)}
    {W : Fin r → X → ℂ} {a : Space (n + 1)} {u : ℕ} {y : Fin r → ℂ} :
    y ∈ submoduleInProof_607 U W a u ↔ ∃ g, U.OpensDifferentiableAtToMulData g ∧ ∀ x ∈ U.Ω, gramEqDet W y x = U.natDegreeIdentity a x ^ u * g x :=
  Iff.rfl

private theorem uLeAdd_2 {k : ℕ} (hk : 0 < k) (u : ℕ) :
    u ≤ k * ((u + k - 1) / k) ∧ k * ((u + k - 1) / k) < u + k := by
  have h1 := Nat.div_add_mod (u + k - 1) k
  have h2 := Nat.mod_lt (u + k - 1) hk
  generalize k * ((u + k - 1) / k) = t at *
  generalize (u + k - 1) % k = q at *
  omega

private theorem uIdentity_37 {k u u' : ℕ} (hk : 0 < k) (hmodImpl : u % k = u' % k)
    (hw : (u + k - 1) / k = (u' + k - 1) / k) : u = u' := by
  have hle : ∀ {x y : ℕ}, x % k = y % k → x < y + k → x / k ≤ y / k := by
    intro x y hxy h
    have ex := Nat.div_add_mod x k
    have eyImpl := Nat.div_add_mod y k
    have hlt : k * (x / k) < k * (y / k + 1) := by
      rw [mul_add, mul_one]
      generalize k * (x / k) = s at *
      generalize k * (y / k) = s' at *
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨h1, h2⟩ := uLeAdd_2 hk u
  obtain ⟨h1Impl, h2'⟩ := uLeAdd_2 hk u'
  rw [hw] at h1 h2
  have hq : u / k = u' / k := le_antisymm (hle hmodImpl (by omega)) (hle hmodImpl.symm (by omega))
  rw [← Nat.div_add_mod u k, ← Nat.div_add_mod u' k, hq, hmodImpl]

theorem injectiveLeSum (c : GeneratorsCondition) {n k r : ℕ} {X : Type} [TopologicalSpace X]
    {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {W : Fin r → X → ℂ} {a : Space (n + 1)} (hU : U.MvPolynomialEvalCondition) (ha : (U.slice a).Δ ≠ 0)
    (hk : 0 < k) (hW : ∀ i, U.OpensDifferentiableAtToMulData (W i)) (hind : LinearIndependent ℂ (fun i => U.Ω.indicator (W i))) :
    ∃ (N : ℕ) (w u m : Fin N → ℕ) (g : ∀ i, Fin (m i) → X → ℂ) (C : ℝ), Function.Injective w ∧
      (∀ i, u i ≤ k * w i ∧ k * w i < u i + k) ∧ (∀ i j, U.OpensDifferentiableAtToMulData (g i j)) ∧
      (∀ i, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (g i j))) ∧
      (∀ i, ∀ x ∈ U.Ω, ‖U.natDegreeIdentity a x‖ ^ (2 * u i) * sNeMass (g i) x ≤ C * sNeMass W x) ∧ r ≤ k * ∑ i, m i := by
  classical
  set A := submoduleInProof_607 U W a
  have hmono : ∀ u, A (u + 1) ≤ A u := by
    rintro u y ⟨g, hg, h⟩
    exact ⟨fun x => U.natDegreeIdentity a x * g x, hfMulApply (differentiableSpace a) hg, fun x hx => by rw [h x hx]; ring⟩
  have hanti : Antitone A := antitone_nat_of_succ_le hmono
  have hzeroImpl : ∀ y : Fin r → ℂ, (∀ x ∈ U.Ω, gramEqDet W y x = 0) → y = 0 := by
    intro y hy
    refine funext ((Fintype.linearIndependent_iff.1 hind) y ?_)
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hx : x ∈ U.Ω
    · simpa [Set.indicator_of_mem hx, gramEqDet] using hy x hx
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, Module.finrank ℂ (A N) ≤ Module.finrank ℂ (A u) := by
    have hex : ∃ m, ∃ u, Module.finrank ℂ (A u) = m := ⟨_, 0, rfl⟩
    obtain ⟨N, hMatrixBound_9⟩ := Nat.find_spec hex
    exact ⟨N, fun u => hMatrixBound_9 ▸ Nat.find_min' hex ⟨u, rfl⟩⟩
  have hbot : A N = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hallImpl : ∀ u, y ∈ A u := by
      intro u
      rcases le_total u N with h | h
      · exact hanti h hy
      · rw [Submodule.eq_of_le_of_finrank_le (hanti h) (hN u)]
        exact hy
    rw [Submodule.mem_bot]
    exact hzeroImpl y ((c.componentsInProof n X U a (gramEqDet W y) hU (elimGtUniv hW y)).2.2 ha fun u => hallImpl u)
  have hQ : ∀ u, ∃ Q : Submodule ℂ (Fin r → ℂ), Q ≤ A u ∧ Disjoint Q (A (u + 1)) ∧
      Module.finrank ℂ Q + Module.finrank ℂ (A (u + 1)) = Module.finrank ℂ (A u) := by
    intro u
    obtain ⟨Q₀, inrInProof_38⟩ := Submodule.exists_isCompl (A (u + 1))
    have hdis : Disjoint (Q₀ ⊓ A u) (A (u + 1)) := Disjoint.mono_left inf_le_left inrInProof_38.disjoint.symm
    refine ⟨Q₀ ⊓ A u, inf_le_right, hdis, ?_⟩
    have hsup : Q₀ ⊓ A u ⊔ A (u + 1) = A u := by
      rw [sup_comm, ← sup_inf_assoc_of_le Q₀ (hmono u), inrInProof_38.sup_eq_top, top_inf_eq]
    have := Submodule.finrank_sup_add_finrank_inf_eq (Q₀ ⊓ A u) (A (u + 1))
    rw [hsup, hdis.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  choose Q hleInProof finBasisInProof_2 finBasisInProof using hQ
  have hg : ∀ u (j : Fin (Module.finrank ℂ (Q u))), ∃ g, U.OpensDifferentiableAtToMulData g ∧
      ∀ x ∈ U.Ω, gramEqDet W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x = U.natDegreeIdentity a x ^ u * g x :=
    fun u j => submoduleIffPow.1 (hleInProof u (Module.finBasis ℂ (Q u) j).2)
  choose subInProof_11 hgf finBasisInProof_3 using hg
  have sliceInProof_18 : ∀ u, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (subInProof_11 u j)) := by
    intro u
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hh : ∀ x ∈ (U.slice a).Ω, (fun x => ∑ j, t j * subInProof_11 u j x) x = 0 := by
      intro x hx
      have := congr_fun ht x
      simpa [Finset.sum_apply, Set.indicator_of_mem hx] using this
    obtain ⟨g', hg', hDerivativeEqAeval⟩ := (c.componentsInProof n X U a _ hU
      (elimGt_7 Finset.univ fun j _ => hfMulApply (cGt_3 (t j)) (hgf u j))).2.1 hh
    set y : Fin r → ℂ := ∑ j, t j • (Module.finBasis ℂ (Q u) j : Fin r → ℂ) with hy
    have hyA : y ∈ A (u + 1) := by
      refine ⟨g', hg', fun x hx => ?_⟩
      have e := hDerivativeEqAeval x hx
      rw [hy, sumIdentity_53]
      simp_rw [finBasisInProof_3 u _ x hx]
      rw [show ∑ j, t j * (U.natDegreeIdentity a x ^ u * subInProof_11 u j x) = U.natDegreeIdentity a x ^ u * ∑ j, t j * subInProof_11 u j x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, e]
      ring
    have hyQ : y ∈ Q u := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Module.finBasis ℂ (Q u) j).2
    have hy0 : y = 0 := Submodule.disjoint_def.1 (finBasisInProof_2 u) y hyQ hyA
    have hsum : ∑ j, t j • Module.finBasis ℂ (Q u) j = 0 := by
      apply Subtype.ext
      simpa [hy] using hy0
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℂ (Q u)).linearIndependent t hsum
  have hbound : ∀ u, ∀ x ∈ U.Ω, ‖U.natDegreeIdentity a x‖ ^ (2 * u) * MilnorWood.sNeMass (subInProof_11 u) x ≤
      (∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2) * MilnorWood.sNeMass W x := by
    intro u x hx
    have e : ‖U.natDegreeIdentity a x‖ ^ (2 * u) * MilnorWood.sNeMass (subInProof_11 u) x =
        ∑ j, ‖gramEqDet W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x‖ ^ 2 := by
      simp only [MilnorWood.sNeMass, detIdentity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [finBasisInProof_3 u j x hx, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => normLeSum_9 W _ x
  have hSeqEqRange : ∀ M, ∑ u ∈ Finset.range M, Module.finrank ℂ (Q u) + Module.finrank ℂ (A M) = r := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have htop : A 0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact ⟨gramEqDet W y, elimGtUniv hW y, fun x _ => by simp⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]
    | succ M ih => rw [Finset.sum_range_succ, add_assoc, finBasisInProof M, ih]
  have hSumBoundLePow : ∑ u ∈ Finset.range N, Module.finrank ℂ (Q u) = r := by
    have := hSeqEqRange N
    rw [hbot, finrank_bot, add_zero] at this
    exact this
  set mm : ℕ → ℕ := fun u => Module.finrank ℂ (Q u)
  have hSLeUniv : ∑ ρ ∈ Finset.range k, ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u = r := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_range.2 (Nat.mod_lt u hk))]
    exact hSumBoundLePow
  obtain ⟨ρ, -, hρr⟩ : ∃ ρ ∈ Finset.range k,
      r ≤ k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u := by
    refine Finset.exists_le_of_sum_le (f := fun _ => r)
      (g := fun ρ => k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u)
      (Finset.nonempty_range_iff.2 hk.ne') ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hSLeUniv]
  set T := (Finset.range N).filter (fun u => u % k = ρ)
  set LinearIndependentEvalCondition : ℕ → ℝ := fun u => ∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2
  have hEquivFinIdentity_5 : ∀ i : Fin T.card, (T.equivFin.symm i : ℕ) % k = ρ := fun i =>
    (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  refine ⟨T.card, fun i => ((T.equivFin.symm i : ℕ) + k - 1) / k, fun i => T.equivFin.symm i,
    fun i => mm (T.equivFin.symm i), fun i => subInProof_11 (T.equivFin.symm i), ∑ u ∈ T, LinearIndependentEvalCondition u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    have := uIdentity_37 hk ((hEquivFinIdentity_5 i).trans (hEquivFinIdentity_5 i').symm) h
    exact T.equivFin.symm.injective (Subtype.ext this)
  · exact fun i => uLeAdd_2 hk _
  · exact fun i j => hgf _ j
  · exact fun i => sliceInProof_18 _
  · intro i x hx
    refine (hbound _ x hx).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Finset.single_le_sum (f := LinearIndependentEvalCondition) (fun u _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _) (T.equivFin.symm i).2
    · simp only [MilnorWood.sNeMass, detIdentity]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · calc r ≤ k * ∑ u ∈ T, mm u := hρr
      _ = k * ∑ i : Fin T.card, mm (T.equivFin.symm i) := by
        rw [Equiv.sum_comp T.equivFin.symm (fun x : T => mm x), Finset.sum_coe_sort T mm]

end Arithmetic.MilnorWood.VolumePositivity.MetricBallTheory.TopologicalSpaceLinearIndependent.OpenFrameMemberRedData
