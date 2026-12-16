import P.EffectiveFaltingsCosets.ExplicitCosetBounds.AbelianSettingCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Preimage
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic.V.EffectiveForm

namespace AbelianSettingCondition_6

theorem sqrtLeExp {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {g r d : ℕ} (hr : r ≤ g) {h submoduleInProof_704 submoduleInProof_25 Sc L : ℝ}
    (hValueNonneg_75 : 0 ≤ submoduleInProof_704) (toBlocksInProof_2 : 0 ≤ submoduleInProof_25) (hL : 1 ≤ L)
    (hSc : Sc ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((G g : ℝ) * (submoduleInProof_704 + submoduleInProof_25 + d)))))
    (hh : h ≤ (G (G g + 3 * g + 1) : ℝ) * (0 + submoduleInProof_704 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L) :
    h ≤ (G' g : ℝ) * (submoduleInProof_704 + submoduleInProof_25) + (G' (g + d) : ℝ) * L := by
  have hG := hJImpl.1
  have hlift := hJImpl.lift
  set A := G (G g + 3 * g + 1) with hA
  set M := (r + 1) * ((r + 1) * ((r + 1) * G g)) with hM
  have hsize : ∀ b, g ≤ b → A * M ≤ G^[5] b ∧ G g + 3 * g + 1 ≤ G^[3] b := by
    intro b hb
    have h1 : G g ≤ G^[1] b := by simpa using hG.powLeSize (i := 1) (j := 1) le_rfl hb
    have h2 : g + 2 ≤ G^[1] b := (hG.addBound_4 g).trans h1
    have h3 : 3 * g + 1 ≤ G^[2] b := by
      have := hG.mulLeMax h2 h2
      nlinarith
    have hg' : G g + 3 * g + 1 ≤ G^[3] b := by
      have := hG.add_memInProof (hG.up h1 (by norm_num : 1 ≤ 2)) h3
      simpa [add_assoc] using this
    have hA' : A ≤ G^[4] b := hG.powBoundInProof_4 hg'
    have hr1 : r + 1 ≤ G^[1] b := by omega
    have hr2Impl : (r + 1) * (r + 1) ≤ G^[2] b := hG.mulLeMax hr1 hr1
    have hr3Impl : (r + 1) * ((r + 1) * (r + 1)) ≤ G^[3] b := hG.mulLeMax (hG.up hr1 (by norm_num)) hr2Impl
    have hM' : M ≤ G^[4] b := by
      have := hG.mulLeMax hr3Impl (hG.up h1 (by norm_num : 1 ≤ 3))
      rw [hM]
      calc (r + 1) * ((r + 1) * ((r + 1) * G g)) = (r + 1) * ((r + 1) * (r + 1)) * G g := by ring
        _ ≤ _ := this
    exact ⟨hG.mulLeMax hA' hM', hg'⟩
  obtain ⟨h5, -⟩ := hsize g le_rfl
  have hc1 : A + A * M ≤ G' g := by
    have hMap_10 : A ≤ G^[5] g := hG.up (hG.powBoundInProof_4 (hsize g le_rfl).2) (by norm_num)
    exact hlift.le (hG.add_memInProof hMap_10 h5) (by norm_num)
  have hc2Impl : A * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by
    obtain ⟨h5', hg3⟩ := hsize (g + d) (by omega)
    have hd : d ≤ G^[5] (g + d) := (Nat.le_add_left d g).trans (hG.bLePow 5 _)
    have hB : G (G g + 3 * g + 1 + d) ≤ G^[6] (g + d) := by
      have hD3EqAdd : d ≤ G^[3] (g + d) := (Nat.le_add_left d g).trans (hG.bLePow 3 _)
      exact hG.up (hG.powBoundInProof_4 (hG.add_memInProof hg3 hD3EqAdd)) (by norm_num)
    exact hlift.le (hG.add_memInProof (hG.mulLeMax h5' hd) hB) (by norm_num)
  have hOneLeC_3 : (A : ℝ) + A * M ≤ G' g := by exact_mod_cast hc1
  have hC2NeNonZeroDivisors : (A : ℝ) * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by exact_mod_cast hc2Impl
  have latticeConditionM : (M : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (G g : ℝ))) := by
    rw [hM]; push_cast; ring
  have hSubmoduleEqBy_59 : Sc ≤ (M : ℝ) * (submoduleInProof_704 + submoduleInProof_25 + d) := by
    rw [latticeConditionM]; nlinarith [hSc]
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ G (G g + 3 * g + 1 + d) := Nat.cast_nonneg _
  calc h ≤ (A : ℝ) * (0 + submoduleInProof_704 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L := hh
    _ ≤ (A : ℝ) * (submoduleInProof_704 + M * (submoduleInProof_704 + submoduleInProof_25 + d)) + (G (G g + 3 * g + 1 + d) : ℝ) * L := by
        gcongr
        linarith
    _ ≤ ((A : ℝ) + A * M) * (submoduleInProof_704 + submoduleInProof_25) + ((A : ℝ) * M * d + G (G g + 3 * g + 1 + d)) * L := by
        have h1 : (A : ℝ) * M * d ≤ A * M * d * L := le_mul_of_one_le_right (by positivity) hL
        nlinarith [mul_nonneg hA0Impl toBlocksInProof_2, mul_nonneg (mul_nonneg hA0Impl hM0Impl) toBlocksInProof_2]
    _ ≤ (G' g : ℝ) * (submoduleInProof_704 + submoduleInProof_25) + (G' (g + d) : ℝ) * L := by
        gcongr

theorem coeffHeightNonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ coeffHeight p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem oneLeLog_20 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end AbelianSettingCondition_6

open SubgroupOfCondition_2 AbelianSettingCondition_6 in
theorem presentationLaw : AbelianSettingCondition_6 := by
  intro aevalAevalInProof presentation G G' hJImpl logHeightInProof_12 frameInProof_98 g F _ A r c X m n σ law hσ hX hPowEqMatrix hsize hSqrtIdentity aevalAevalPresentation P z hz hP
  obtain ⟨n₀, ρ, ω, submoduleCompletion, f, hρ, span, closed, hΛ, hf⟩ := mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  haveI : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  let S : UltrafilterTendstoTendstoCharZero := UltrafilterTendstoTendstoCharZero.mk F r (Fin n₀) ρ hρ ω submoduleCompletion span closed Algebraic
  have hCutEqMin : ∀ Q y, c.EtaleCoordinates_2 Q y → (Set.range Q.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
    intro Q y hQ
    have hy0 : y ≠ 0 := ((hf Q y).2 hQ).lamNeZero
    refine ⟨fun h => (hX y hy0).2 ⟨Q, hQ, h⟩, fun h => ?_⟩
    obtain ⟨Q', hQ', hX'⟩ := (hX y hy0).1 h
    have e : f (.ofMul Q') = f (.ofMul Q) := LogForms.Point.SrcCompatAevalIffTgtData.ext ((hf Q' y).2 hQ') ((hf Q y).2 hQ)
    have e' : Q' = Q := by simpa using f.injective e
    exact e' ▸ hX'
  have hPresentation := subringIffEval hf hCutEqMin
  obtain ⟨cc, hexpr, hcc⟩ := logHeightInProof_12 S g m n σ law hΛ hσ
    (fun y hy0 hy => by
      obtain ⟨Q, hQ, -⟩ := (hX y hy0).1 hy
      exact ⟨f (.ofMul Q), (hf Q y).2 hQ⟩)
    (fun P₁ Q₁ x y hP₁ hQ₁ hx hy => by
      obtain ⟨P', rfl⟩ : ∃ P', f (.ofMul P') = P₁ := ⟨(f.symm P₁).toMul, by simp⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', f (.ofMul Q') = Q₁ := ⟨(f.symm Q₁).toMul, by simp⟩
      have h := hPowEqMatrix P' Q' x y ((hPresentation P').1 hP₁) ((hPresentation Q').1 hQ₁) ((hf P' x).1 hx) ((hf Q' y).1 hy)
      refine ⟨h.1, fun j l hjl => ?_⟩
      have := (hf (P' * Q'⁻¹) _).2 (h.2 j l hjl)
      rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg] at this)
    hsize hSqrtIdentity aevalAevalPresentation
  rcases frameInProof_98 S (G g + 3 * g + 1) (r + 1) (Fin m) σ cc hσ hexpr (by show Fintype.card (Fin m) + r + (r + 1) ≤ _; simp only [Fintype.card_fin]; omega)
    (fun i => (hSqrtIdentity i).trans (by omega)) (fun i b l => (hcc i b l).1.trans (by omega)) z (f (.ofMul P))
    ((hf P _).2 hz) ((hPresentation P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimageImpl f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimageImpl, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← hPresentation, ofMul_mul, map_add]
      exact hb _ ((mem_preimageImpl f H b).1 hb')
  · have h0 : S.ω.heightOneSpectrumValuation_2 z = 0 := valueEqZero_145 hΛ z
    rw [h0] at hz'
    refine .inr (sqrtLeExp hJImpl (by omega : r ≤ g)
      (Finset.sum_nonneg fun i _ => coeffHeightNonneg (σ i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => coeffHeightNonneg (law j l))
      (oneLeLog_20 F) ?_ hz')
    calc ∑ a, ∑ b, ∑ l, coeffHeight (cc a b l)
        ≤ ∑ _a : Fin (r + 1), ∑ _b : Fin (r + 1), ∑ _l : Fin (r + 1), (G g : ℝ) *
          (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) + (finrank ℚ F : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => (hcc a b l).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cutPresentation_3 : AbelianSettingCondition_4 := by
  intro aevalAevalInProof cut presentation F _ A r c X hX
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := cut F A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, -, -, hΛ, hf⟩ := SubgroupOfCondition_2.mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  have hsplit : ∀ y : Fin (r + 1) → Algebraic, (∀ i, aeval y (Fin.append ρ σ i) = 0) ↔
      (∀ i, aeval y (ρ i) = 0) ∧ ∀ i, aeval y (σ i) = 0 := fun y =>
    ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd n' i), fun i => by simpa using h (Fin.natAdd n i)⟩,
      fun h i => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i
        | right i => simpa using h.2 i⟩
  refine ⟨n + n', G.n, Fin.append ρ σ, G.law, fun i => ?_, fun y hy0 => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hρ i
    | right i => simpa using hEqInvOfMulEqOneLeftIdentity i
  · rw [hsplit]
    constructor
    · rintro ⟨hSubmoduleEqBy, hAlgebraMapNeMapZero_2⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hy0
      obtain ⟨Q, hQ⟩ : ∃ Q : G.Point Algebraic, Q.SrcCompatAevalIffTgtData y :=
        LogForms.Point.existsPoint (ω := ω) hρ hSubmoduleEqBy ⟨o, hΛ o, ho⟩
      have hc : c.EtaleCoordinates_2 (f.symm Q).toMul y := (hf _ y).1 (by simpa using hQ)
      exact ⟨_, hc, (hσ _ y hc).2 hAlgebraMapNeMapZero_2⟩
    · rintro ⟨Q, hQ, hQLeX⟩
      have hQ' := (hf Q y).2 hQ
      exact ⟨fun i => hQ'.aevalIffEval hρ i, (hσ Q y hQ).1 hQLeX⟩
  · intro P Q x y _ _ hx hy
    have hx' := (hf P x).2 hx
    have hy' := (hf Q y).2 hy
    refine ⟨G.complete Algebraic _ _ x y hx' hy', fun j l hjl => (hf _ _).1 ?_⟩
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
    exact G.sound Algebraic _ _ x y hx' hy' j l hjl

end AbelianSetting
