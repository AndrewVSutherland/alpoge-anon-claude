import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology Equiv

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space)

variable {d : ℕ}

private def toLexInProof_7 (y : Space d) (i : Fin d) : ℝ ×ₗ ℝ := toLex ((y i).re, (y i).im)

private def uNeFinrank (y : Space d) : Perm (Fin d) := (Tuple.sort (toLexInProof_7 y))⁻¹

private theorem toLexIff_3 (y y' : Space d) (i j : Fin d) :
    toLexInProof_7 y i < toLexInProof_7 y' j ↔ (y i).re < (y' j).re ∨ (y i).re = (y' j).re ∧ (y i).im < (y' j).im :=
  Prod.Lex.toLex_lt_toLex

private theorem injectiveToLex {y : Space d} (hy : Function.Injective y) :
    Function.Injective (toLexInProof_7 y) := by
  intro i j h
  apply hy
  simp only [toLexInProof_7, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private theorem toLexIff_4 {y : Space d} (hy : Function.Injective y) (i j : Fin d) :
    uNeFinrank y i < uNeFinrank y j ↔ toLexInProof_7 y i < toLexInProof_7 y j := by
  have hm : StrictMono (toLexInProof_7 y ∘ Tuple.sort (toLexInProof_7 y)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((injectiveToLex hy).comp (Tuple.sort _).injective)
  have h := hm.lt_iff_lt (a := uNeFinrank y i) (b := uNeFinrank y j)
  simp only [Function.comp_apply, uNeFinrank, Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private def EndKahlerShiftKahlerData (y y' : Space d) : Prop :=
  ∀ i j, ((y i).re < (y j).re → (y' i).re < (y' j).re) ∧ ((y i).im < (y j).im → (y' i).im < (y' j).im)

private theorem unfoldEventuallyAll (y : Space d) : ∀ᶠ y' in 𝓝 y, EndKahlerShiftKahlerData y y' := by
  unfold EndKahlerShiftKahlerData
  simp only [eventually_all]
  intro i j
  have hreImpl : ∀ k, Continuous fun y' : Space d => (y' k).re := fun k =>
    Complex.continuous_re.comp (continuous_apply k)
  have himImpl : ∀ k, Continuous fun y' : Space d => (y' k).im := fun k =>
    Complex.continuous_im.comp (continuous_apply k)
  refine Eventually.and ?_ ?_
  · by_cases h : (y i).re < (y j).re
    · filter_upwards [(hreImpl i).continuousAt.eventually_lt (hreImpl j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (y i).im < (y j).im
    · filter_upwards [(himImpl i).continuousAt.eventually_lt (himImpl j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem expEqCos_2 (φ : ℝ) (w : ℂ) :
    (Complex.exp (-φ * Complex.I) * w).re = w.re * Real.cos φ + w.im * Real.sin φ := by
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem cosPos {S : Finset (Fin d)} {y : Space d} {φ : ℝ} (h : SubmoduleLiftCondition S y φ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) : 0 < (y j - y i).re * Real.cos φ + (y j - y i).im * Real.sin φ := by
  have := h i hi j hj
  rwa [expEqCos_2] at this

private theorem sinBound (φ : ℝ) :
    (Even ⌊φ / Real.pi⌋ → 0 ≤ Real.sin φ) ∧ (¬Even ⌊φ / Real.pi⌋ → Real.sin φ ≤ 0) := by
  set k := ⌊φ / Real.pi⌋
  have hk : (k : ℝ) * Real.pi ≤ φ := by
    have := Int.floor_le (φ / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk' : φ < (k + 1) * Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  have sinInProof_5 : Real.sin φ = (-1) ^ k * Real.sin (φ - k * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
  have ht : 0 ≤ Real.sin (φ - k * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [sinInProof_5, he.neg_one_zpow, one_mul]
    exact ht
  · rw [sinInProof_5, (Int.not_even_iff_odd.mp ho).neg_one_zpow]
    linarith

private theorem evenInProof_7 {S : Finset (Fin d)} {y : Space d} {k : ℤ} (h : SubmoduleLiftCondition S y (k * Real.pi))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∉ S) :
    (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re) := by
  have := cosPos h hi hj
  rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, Complex.sub_re] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_one_zpow] at this
    linarith
  · rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at this
    linarith

private theorem liftEqOne (B : GrpSubgroupResidualMulAutData d) : B.lift 1 = 1 := by
  have h := B.lift_mul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

private theorem xInProof_11 {x x' x'' : Space d} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hx'' : Function.Injective x'') (h₁ : EndKahlerShiftKahlerData x x')
    (h₂ : EndKahlerShiftKahlerData x' x'') : ArithmeticOrderCondition (uNeFinrank x' * (uNeFinrank x)⁻¹) (uNeFinrank x'' * (uNeFinrank x')⁻¹) := by
  intro p q hpq hqp
  obtain ⟨i, rfl⟩ := (uNeFinrank x).surjective p
  obtain ⟨j, rfl⟩ := (uNeFinrank x).surjective q
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
  rw [toLexIff_4 hx, toLexIff_3] at hpq
  rw [toLexIff_4 hx', toLexIff_3] at hqp
  rw [toLexIff_4 hx'', toLexIff_3]
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ i j).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have himImpl := (h₁ i j).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ j i).1 h')
    · linarith

private def liftInProof_34 (B : GrpSubgroupResidualMulAutData d) (y y' : {y : Space d // Function.Injective y}) : B.G :=
  B.lift (uNeFinrank y'.1 * (uNeFinrank y.1)⁻¹)

private theorem liftInProof_25 (B : GrpSubgroupResidualMulAutData d) : ArithmeticConeCondition (liftInProof_34 B) := by
  refine ⟨fun x => by simp [liftInProof_34, liftEqOne], fun x => ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (unfoldEventuallyAll x.1)] with x' h₁
  filter_upwards [(continuous_subtype_val.tendsto x').eventually (unfoldEventuallyAll x'.1)] with x'' h₂
  simp only [liftInProof_34]
  rw [← B.lift_mul _ _ (xInProof_11 x.2 x'.2 x''.2 h₁ h₂)]
  congr 1
  group

private def evenLow (B : GrpSubgroupResidualMulAutData d) (P : Finset (Fin d)) (k : ℤ) : B.T :=
  (B.z ^ (k / 2)) (if Even k then B.low P else B.high P)

private theorem powIdentity_1194 (B : GrpSubgroupResidualMulAutData d) (g : B.G) (n : ℤ) (t : B.T) :
    g • (B.z ^ n) t = (B.z ^ n) (g • t) := by
  have hc : Commute B.z (MulAction.toPerm g) := Equiv.ext fun t => by
    simp [Perm.mul_apply, B.mulIdentity_93]
  have := congrArg (fun f : Perm B.T => f t) (hc.zpow_left n).eq
  simpa [Perm.mul_apply] using this.symm

private theorem evenLowIdentity_2 (B : GrpSubgroupResidualMulAutData d) (P : Finset (Fin d)) (k : ℤ) :
    evenLow B P (k + 2) = B.z (evenLow B P k) := by
  have h₁ : (k + 2) / 2 = 1 + k / 2 := by omega
  have h₂ : Even (k + 2) ↔ Even k := by simp [parity_simps]
  simp only [evenLow, h₁, h₂, zpow_add, zpow_one, Perm.mul_apply]

private theorem toEmbeddingNeUniv {S : Finset (Fin d)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (y : Space d) :
    (S.map (uNeFinrank y).toEmbedding).Nonempty ∧ S.map (uNeFinrank y).toEmbedding ≠ Finset.univ := by
  refine ⟨hS.map, fun h => hS' ?_⟩
  ext i
  have := h ▸ Finset.mem_univ (uNeFinrank y i)
  simpa [Finset.mem_map_equiv] using this

private theorem toEmbeddingIdentity_2 (y y' : Space d) (S : Finset (Fin d)) :
    (S.map (uNeFinrank y).toEmbedding).map (uNeFinrank y' * (uNeFinrank y)⁻¹).toEmbedding = S.map (uNeFinrank y').toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext i
  simp

private theorem evenLowEqLift (B : GrpSubgroupResidualMulAutData d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y y' : Space d} (hy : Function.Injective y) (hy' : Function.Injective y')
    (hn : EndKahlerShiftKahlerData y y') {φ : ℝ} (hsep : SubmoduleLiftCondition S y φ) :
    evenLow B (S.map (uNeFinrank y').toEmbedding) ⌊φ / Real.pi⌋ =
      B.lift (uNeFinrank y' * (uNeFinrank y)⁻¹) • evenLow B (S.map (uNeFinrank y).toEmbedding) ⌊φ / Real.pi⌋ := by
  obtain ⟨hP, hP'⟩ := toEmbeddingNeUniv hS hS' y
  have hclImpl := B.hPNeUniv _ hP hP'
  simp only [evenLow, powIdentity_1194]
  congr 1
  split_ifs with he
  · rw [(hclImpl.1 _ ?_), toEmbeddingIdentity_2]
    intro p hp q hq hqp
    obtain ⟨i, rfl⟩ := (uNeFinrank y).surjective p
    obtain ⟨j, rfl⟩ := (uNeFinrank y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [toLexIff_4 hy, toLexIff_3] at hqp
    rw [toLexIff_4 hy', toLexIff_3]
    rcases hqp with h | ⟨h, h'⟩
    · exact Or.inl ((hn j i).1 h)
    · have := cosPos hsep hp hq
      have hs := (sinBound φ).1 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith
  · rw [(hclImpl.2.1 _ ?_), toEmbeddingIdentity_2]
    intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := (uNeFinrank y).surjective p
    obtain ⟨j, rfl⟩ := (uNeFinrank y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [toLexIff_4 hy, toLexIff_3] at hpq
    rw [toLexIff_4 hy', toLexIff_3]
    rcases hpq with h | ⟨h, h'⟩
    · exact Or.inl ((hn i j).1 h)
    · have := cosPos hsep hp hq
      have hs := (sinBound φ).2 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith

private theorem evenLowIdentity (B : GrpSubgroupResidualMulAutData d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y : Space d} (hy : Function.Injective y) {k : ℤ}
    (h : ∀ i ∈ S, ∀ j ∉ S, (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re)) :
    evenLow B (S.map (uNeFinrank y).toEmbedding) (k - 1) = evenLow B (S.map (uNeFinrank y).toEmbedding) k := by
  obtain ⟨hP, hP'⟩ := toEmbeddingNeUniv hS hS' y
  have hclImpl := B.hPNeUniv _ hP hP'
  simp only [evenLow]
  by_cases he : Even k
  · have ho : ¬Even (k - 1) := by simp [he]
    have hq : (k - 1) / 2 = k / 2 - 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, hclImpl.2.2.2 ?_, zpow_sub_one, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (uNeFinrank y).surjective p
    obtain ⟨j, rfl⟩ := (uNeFinrank y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [toLexIff_4 hy, toLexIff_3]
    exact Or.inl ((h i hp j hq).1 he)
  · have ho : Even (k - 1) := by simpa [Int.even_sub] using he
    have hq : (k - 1) / 2 = k / 2 := by
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, hclImpl.2.2.1 ?_]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (uNeFinrank y).surjective p
    obtain ⟨j, rfl⟩ := (uNeFinrank y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [toLexIff_4 hy, toLexIff_3]
    exact Or.inl ((h i hp j hq).2 he)

private theorem mulIdentity_1510 (φ : ℝ) : ∀ᶠ φ' in 𝓝 φ, ⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
    (⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) := by
  set k := ⌊φ / Real.pi⌋
  have hc : Tendsto (fun φ' : ℝ => φ' / Real.pi) (𝓝 φ) (𝓝 (φ / Real.pi)) :=
    (continuous_id.div_const _).tendsto φ
  have hlo := Int.floor_le (φ / Real.pi)
  have hhi := Int.lt_floor_add_one (φ / Real.pi)
  have h₁ : ∀ᶠ φ' in 𝓝 φ, (k : ℝ) - 1 < φ' / Real.pi := hc.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ φ' in 𝓝 φ, φ' / Real.pi < k + 1 := hc.eventually (gt_mem_nhds hhi)
  by_cases hk : (k : ℝ) < φ / Real.pi
  · filter_upwards [h₂, hc.eventually (lt_mem_nhds hk)] with φ' a b
    left
    rw [Int.floor_eq_iff]
    exact ⟨b.le, a⟩
  · have hr : φ / Real.pi = k := le_antisymm (not_lt.mp hk) hlo
    filter_upwards [h₁, h₂] with φ' a b
    by_cases hk' : (k : ℝ) ≤ φ' / Real.pi
    · left
      rw [Int.floor_eq_iff]
      exact ⟨hk', b⟩
    · right
      refine ⟨?_, ?_⟩
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · rw [div_eq_iff Real.pi_ne_zero] at hr
        exact hr

private theorem addIdentity_1197 (φ : ℝ) :
    ⌊(φ + 2 * Real.pi) / Real.pi⌋ = ⌊φ / Real.pi⌋ + 2 := by
  rw [add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.floor_add_ofNat]

theorem liftHS : SpaceInjectiveCondition := by
  intro d B
  refine ⟨liftInProof_34 B, liftInProof_25 B, fun S hS hS' =>
    ⟨fun x => evenLow B (S.map (uNeFinrank x.1.1).toEmbedding) ⌊x.2 / Real.pi⌋, fun x hx => ?_,
      fun y φ => ?_⟩⟩
  · obtain ⟨⟨y, hy⟩, φ⟩ := x
    have valuationAlgebraMap_5 : ∀ᶠ x' : {y : Space d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        EndKahlerShiftKahlerData y x'.1.1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).eventually (unfoldEventuallyAll y)
    have hangle : ∀ᶠ x' : {y : Space d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        ⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
          (⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) :=
      Tendsto.eventually (continuous_snd.tendsto ((⟨y, hy⟩, φ) : {y : Space d // Function.Injective y} × ℝ))
        (mulIdentity_1510 φ)
    filter_upwards [valuationAlgebraMap_5, hangle] with x' h₁ h₂
    simp only [liftInProof_34]
    rw [← evenLowEqLift B hS hS' hy x'.1.2 h₁ hx]
    rcases h₂ with h | ⟨h, hφ⟩
    · rw [h]
    · rw [h]
      refine evenLowIdentity B hS hS' x'.1.2 fun i hi j hj => ?_
      have hs := evenInProof_7 (hφ ▸ hx : SubmoduleLiftCondition S y (⌊φ / Real.pi⌋ * Real.pi)) hi hj
      exact ⟨fun he => (h₁ i j).1 (hs.1 he), fun ho => (h₁ j i).1 (hs.2 ho)⟩
  · simp only
    rw [addIdentity_1197]
    exact evenLowIdentity_2 B _ _

end Arithmetic.MilnorWood.Order
