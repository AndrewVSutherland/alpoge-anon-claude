module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.DivisorialModels.PairBasis
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinrankIdentityFinitePlace
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights
open Arithmetic.ExplicitHeights.LiftLangCondition (pairInProof_3 matrixDetEqPair pairGtPow exceptionalInProof algOfSize
  boundedDegree_9 pointEq algebraMapInProof_2 mvPolynomialIdentity_16 logHeightBound_4 logNonneg)

private theorem hunitMulEqZeroOfLeft {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (hjacImpl : ∀ u : Fin P.n → P.K, P.matrixDet u = (pairInProof_3 P b).matrixDet u * δ)
    (h : ValuationSubringIsDivisorial P m k f) : ValuationSubringIsDivisorial (pairInProof_3 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have hJImpl := hjacImpl u
  refine ⟨u, fun h0 => hu (by rw [hJImpl]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (pairInProof_3 P b).matrixDet u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (pairInProof_3 P b).matrixDet u ^ m) = f / (P.x c ^ k * P.matrixDet u ^ m) := by
    rw [hJImpl]
    ring
  rw [e]
  exact hmem

private theorem exceptionalLeLogHeight {G : ℕ → ℕ} (hG : ValuationCondition G) (logHeightInProof_12 : SizeCalculus.ModelCondition G) (errInProof_14 : PairAlgOfSizeCondition_4 G)
    (hGE : PairSpecialisesCondition G) (hHG : ErrPairCondition G) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ)
    (flatAlgebraMap : PairNumberFieldCondition_3 e err) (he : ∀ g d, G g ≤ e g d) (hErrBound : ∀ g d L, 0 ≤ L → 0 ≤ err g d L)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hB : QuotOfSizeMatrixDetCondition g P T m k f)
    (hF : ∀ i, ValuationSubringIsDivisorial P m k (f i)) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    Exceptional (G (e (G g) (finrank ℚ F) + G g)) (y ∘ T) ∨ Exceptional (e (G g) (finrank ℚ F)) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + G g) := by
  classical
  have logHeightInProof_8 := hB.1
  have hg : g ≤ G g := (hG.valuationStrictBound_2 g).le
  by_cases hf : f = 0
  · right; right
    have hzeroImpl : (fun i => aeval y (p i)) = 0 := funext fun i =>
      hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [hzeroImpl, logHeight_zero, zero_div]
    have h1 := (PairForm.finrankIdentityFinitePlace P F y).2.1
    have h2 := logHeight_nonneg y
    have h3 := hErrBound (G g) (finrank ℚ F) _ (logNonneg F)
    have h4 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ 1 / (g + 1) := by positivity
    have h6Impl : (0 : ℝ) ≤ k + 1 / (g + 1) := by positivity
    have h7 : (0 : ℝ) ≤ m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) h4
    have h8Impl : (0 : ℝ) ≤ m * P.heightOneSpectrumValuation y := mul_nonneg (Nat.cast_nonneg _) h1
    have h9Impl : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := mul_nonneg h6Impl (div_nonneg h2 h4)
    have h10Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    linarith
  obtain ⟨b, δ, hδ, hD, hjacImpl⟩ := matrixDetEqPair P T logHeightInProof_8
  have hB' : QuotOfSizeMatrixDetCondition g (pairInProof_3 P b) T m k fun i => f i / δ ^ m := pairGtPow hjacImpl hB
  have hF' : ∀ i, ValuationSubringIsDivisorial (pairInProof_3 P b) m k (f i / δ ^ m) := fun i => hunitMulEqZeroOfLeft hjacImpl (hF i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  set d := finrank ℚ F
  have hle : G g ≤ e (G g) d + G g := Nat.le_add_left _ _
  rcases hGE (e (G g) d + G g) P T (boundedDegree_9 (hg.trans hle) logHeightInProof_8) F y hy with hE | ⟨z, hz, hzy⟩
  · exact Or.inl hE
  rcases hHG e err flatAlgebraMap g (pairInProof_3 P b) T m k N _ hB' hD hF' hf' F z hz with hE | hH
  · refine Or.inr (Or.inl ?_)
    have hc : z.val ∘ P.x ∘ T = y ∘ T := by rw [← hzy]; rfl
    exact hc ▸ hE
  right; right
  change logHeight (z.val ∘ fun i => f i / δ ^ m) / d ≤ m * P.heightOneSpectrumValuation (z.val ∘ P.x) +
    (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / d) + _ at hH
  rw [hzy] at hH
  refine le_trans ?_ hH
  have hA := (errInProof_14 g (pairInProof_3 P b) T m k N _ hB' hD).1
  have hmem : ∀ i, f i / δ ^ m ∈ z.A := fun i => hz _ (algOfSize hle (hA i))
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have hinv : (f i₀ / δ ^ m)⁻¹ ∈ z.A :=
    hz _ (algOfSize ((he (G g) d).trans (Nat.le_add_right _ _)) ((logHeightInProof_12.1 E (G g) _ _ (hA i₀) (hA i₀)).2.2.2.1))
  have hValuationBound : z.val 1 = 1 := by rw [pointEq z z.A.one_mem]; exact map_one z.φ
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := algebraMapInProof_2 z (hmem i₀) hinv
    rw [mul_inv_cancel₀ hf₀, hValuationBound] at h1
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact one_ne_zero h1
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz _ (algOfSize (hg.trans hle) (logHeightInProof_8.2.2.1 c))
  have hvalImpl : (fun c => z.val (P.x c)) = y := hzy
  have hp : logHeight (fun i => aeval y (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine logHeightBound_4 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := mvPolynomialIdentity_16 z P.x hxA (p i)
    have hj := mvPolynomialIdentity_16 z P.x hxA (p j)
    rw [hvalImpl] at hi hj
    simp only [Function.comp_apply]
    rw [← hi.2, ← hj.2, ← algebraMapInProof_2 z hi.1 (hmem j), ← algebraMapInProof_2 z hj.1 (hmem i), hK]
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)

private theorem powBoundInProof_140 {G G' : ℕ → ℕ} (hL : Lift G G') (g d : ℕ) :
    g * G (G g + d) + G g ≤ G' (g + d) ∧ G (G (G g + d) + G g) ≤ G' (g + d) ∧ G (G g + d) ≤ G' (g + d) ∧
      G (G (G g) + G g) ≤ G' g ∧ G (G g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[0] (g + d) := Nat.le_add_right g d
  have hd : d ≤ G^[0] (g + d) := Nat.le_add_left d g
  have h1 : G g ≤ G^[0 + 1] (g + d) := hG.powBoundInProof_4 h0
  have h2 : G g + d ≤ G^[0 + 1 + 1] (g + d) := hG.add_memInProof h1 (hG.up hd (by norm_num))
  have h3 : G (G g + d) ≤ G^[0 + 1 + 1 + 1] (g + d) := hG.powBoundInProof_4 h2
  have h4 : g * G (G g + d) ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.mulLeMax (hG.up h0 (by norm_num)) h3
  have h5 : G (G g + d) + G g ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.add_memInProof h3 (hG.up h1 (by norm_num))
  have mvPolynomialInProof : g ≤ G^[0] g := le_rfl
  have k1Impl : G g ≤ G^[0 + 1] g := hG.powBoundInProof_4 mvPolynomialInProof
  have k2Impl : G (G g) ≤ G^[0 + 1 + 1] g := hG.powBoundInProof_4 k1Impl
  have k3 : G (G g) + G g ≤ G^[0 + 1 + 1 + 1] g := hG.add_memInProof k2Impl (hG.up k1Impl (by norm_num))
  exact ⟨hL.le (hG.add_memInProof h4 (hG.up h1 (by norm_num))) (by norm_num), hL.le (hG.powBoundInProof_4 h5) (by norm_num),
    hL.le h3 (by norm_num), hL.le (hG.powBoundInProof_4 k3) (by norm_num), hL.le k2Impl (by norm_num)⟩

theorem errLogNonneg : Arithmetic.DivisorialModels.LiftLangCondition := by
  intro G G' hL logHeightInProof_12 errInProof_14 hGE hHG
  have hG := hL.1
  refine ⟨fun flatAlgebraMap => ?_, fun flatAlgebraMap => ?_⟩
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have hmgImpl : m ≤ g := by have := hB.2.1; omega
    have hkeyImpl := powBoundInProof_140 hL g (finrank ℚ F)
    rcases exceptionalLeLogHeight hG logHeightInProof_12 errInProof_14 hGE hHG _ _ flatAlgebraMap (fun _ _ => le_rfl)
        (fun _ _ _ h => mul_nonneg (Nat.cast_nonneg _) (by linarith)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (exceptionalInProof hkeyImpl.2.2.2.1 hE)
    · exact Or.inl (exceptionalInProof hkeyImpl.2.2.2.2 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hL0Impl := logNonneg F
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast hmgImpl
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast hkeyImpl.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set A : ℝ := 1 + Real.log |(discr F : ℝ)|
      have hA : 1 ≤ A := by simp only [A]; linarith
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have s1 : m * (X * A) / finrank ℚ F ≤ m * (X * A) := div_le_self (by positivity) hd
      have s2 : m * (X * A) ≤ g * (X * A) := mul_le_mul_of_nonneg_right hm (by positivity)
      have s3Impl : (G g : ℝ) ≤ G g * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA
      have s4Impl : ((g : ℝ) * X + G g) * A ≤ G' (g + finrank ℚ F) * A := mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have hmgImpl : m ≤ g := by have := hB.2.1; omega
    have hkeyImpl := powBoundInProof_140 hL g (finrank ℚ F)
    rcases exceptionalLeLogHeight hG logHeightInProof_12 errInProof_14 hGE hHG _ _ flatAlgebraMap (fun g' d => hG.1 (Nat.le_add_right g' d))
        (fun _ _ _ h => add_nonneg h (Nat.cast_nonneg _)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (exceptionalInProof hkeyImpl.2.1 hE)
    · exact Or.inl (exceptionalInProof hkeyImpl.2.2.1 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast hmgImpl
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast hkeyImpl.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set L : ℝ := Real.log |(discr F : ℝ)|
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have e1 : m * (L + X) / finrank ℚ F = m * (L / finrank ℚ F) + m * X / finrank ℚ F := by ring
      have s1 : m * X / finrank ℚ F ≤ m * X := div_le_self (by positivity) hd
      have s2 : m * X ≤ g * X := mul_le_mul_of_nonneg_right hm hX
      linarith

end Arithmetic.DivisorialModels
