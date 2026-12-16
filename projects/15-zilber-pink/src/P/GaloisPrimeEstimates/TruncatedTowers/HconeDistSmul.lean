module
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.spanGt {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → σ) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) (ha : ∀ α, MeasurableCondition sc.n (a α))
    {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ} (J : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, MixedSampleSpace → ZMod (q i)) (hZImpl : ∀ i ∈ s, IsUniformLocal (Z i)) (V : σ → MixedSampleSpace → ℤ)
    (hV : ∀ i ∈ s, V (e i) = lieLeNorm (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (heImpl : 60 * N * e₀ ≤ sc.e)
    (hG₀ : 1 ≤ G₀) (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.SubmoduleZModCondition sc a V (boxSum s fun i => (J i).Y (Z i)) := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hLogBound : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hScInProof_2 : (0 : ℝ) < G₀ := by linarith
  have hOneBound_35 : e₀ ≤ 1 := by nlinarith
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have frameInProof_2 : S ≤ 3 * N * G₀ := by rw [hSdef]; nlinarith
  have hPowEqLeRfl : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [hSdef]; positivity
  have hL0Impl : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀, hSdef]; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hGLeLamIdentity : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log hNpos hN'
        _ = sc.T := Real.log_exp _
    have h6Impl : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hPowEqLeRfl
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) hNpos).ne' (div_pos hScInProof_2 he₀).ne',
            Real.log_mul (by norm_num) hNpos.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hLdef] at hL0Impl hL
  obtain ⟨matrixInProof_38, hMatrixAlgebraMap⟩ : ∃ matrixInProof_38 : ℝ, matrixInProof_38 = N * G₀ + 2000 * N * S * L := ⟨_, rfl⟩
  have hSLImpl : S * L ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul frameInProof_2 hL hL0Impl (by positivity)
  have hMatrixIdentity_11 : 0 ≤ matrixInProof_38 := by
    rw [hMatrixAlgebraMap]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ 2000 * (N : ℝ) * (S * L) := mul_nonneg (by positivity) (mul_nonneg hS0 hL0Impl)
    linarith
  have cardInProof_125 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have hHt : matrixInProof_38 ≤ sc.G := by
    have h1 : 2000 * (N : ℝ) * (S * L) ≤ 2000 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left hSLImpl (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ N ^ 2 * G₀ * sc.T := by
      have := mul_le_mul_of_nonneg_left cardInProof_125 (by positivity : (0 : ℝ) ≤ N * G₀)
      linarith
    rw [hMatrixAlgebraMap]
    linarith
  have hSLeSubmoduleCompletion : 2 * S ≤ sc.G := by
    have h6Impl : (6 : ℝ) ≤ 10 ^ 5 * (N * sc.T) := by linarith
    have := mul_le_mul_of_nonneg_left h6Impl (by positivity : (0 : ℝ) ≤ N * G₀)
    linarith
  have hMulBound_25 : (N : ℝ) ≤ sc.G := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5 * (N * sc.T) * G₀ := by
      have := mul_le_mul cardInProof_125 hG₀ (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hIndepGt
  have hΛ : 8 * S * N ^ 3 * matrixInProof_38 / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.hPowBound
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have hPowEqPowLeOne_2 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have hPowIdentity_95 : (64 : ℝ) ≤ sc.G ^ 15 :=
      calc (64 : ℝ) ≤ 100 ^ 15 := by norm_num
        _ ≤ sc.G ^ 15 := pow_le_pow_left₀ (by norm_num) hG 15
    have hPowBound_4 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) hMulBound_25 3
    have hReal : S ≤ sc.G := by linarith
    have hPowEqMulLeMul_2 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul hReal hPowBound_4 (by positivity) (by linarith)
    have hCsubN : S * N ^ 3 * matrixInProof_38 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul hPowEqMulLeMul_2 hHt hMatrixIdentity_11 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * matrixInProof_38 := mul_nonneg (mul_nonneg hS0 (by positivity)) hMatrixIdentity_11
    have h8Impl : S * N ^ 3 * matrixInProof_38 * sc.e ^ 17 ≤ sc.G * sc.G ^ 3 * sc.G * 1 := mul_le_mul hCsubN hPowEqPowLeOne_2 (by positivity) (by positivity)
    have mvPolynomialInProof_45 : 0 ≤ sc.G ^ 5 := by positivity
    have hMDivisibility := mul_le_mul_of_nonneg_right hPowIdentity_95 mvPolynomialInProof_45
    have e1 : 8 * S * N ^ 3 * matrixInProof_38 * (8 * sc.e ^ 17) = 64 * (S * N ^ 3 * matrixInProof_38 * sc.e ^ 17) := by ring
    have e2 : sc.G * sc.G ^ 3 * sc.G * 1 = sc.G ^ 5 := by ring
    have e3Impl : sc.G ^ 15 * sc.G ^ 5 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h8Impl
    rw [e3Impl] at hMDivisibility
    linarith
  have hValueNonneg_27 : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← hLdef, ← hMatrixAlgebraMap]; exact hΛ
  obtain ⟨hLamMembership, hOrderOfEqP⟩ := w.spanGtDist s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω
    (fun i hi => (J i).mean _ (hZImpl i hi)) (fun i hi => (J i).approx _ (hZImpl i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ hOneBound_35 (by positivity) hSdef hValueNonneg_27
  simp only [one_smul] at hLamMembership hOrderOfEqP
  rw [← hLdef, ← hMatrixAlgebraMap] at hLamMembership
  refine ⟨w.spanEqZero_5 s _ fun i hi => (J i).mean _ (hZImpl i hi),
    PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (w := w) hLamMembership hSLeSubmoduleCompletion hHt (by nlinarith), ?_⟩
  have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm (Z i)) →
      dist (w.A.reduceFiltration P ((J i).Y (Z i))) (w.coneImpl P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (hZImpl i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at hCardEqStep
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hSmoothHypersurfacesEqIdx : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by nlinarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hCardEqStep hOrderOfEqP) hSmoothHypersurfacesEqIdx ?_
  rintro P _ ⟨hn, hm⟩ E hE hEV
  have hHyx := evalAddMonoidHomZMod hE
  rw [← w.spanIdentity_20 P sc.n a ha E hE s e he ha0]
  calc dist (w.A.reduceFiltration P (boxSum s fun i => (J i).Y (Z i))) (boxSum s fun i => w.coneImpl P sc.n (a (e i)) (E (e i)))
      ≤ dist (w.A.reduceFiltration P (boxSum s fun i => (J i).Y (Z i))) (boxSum s fun i => w.A.reduceFiltration P ((J i).Y (Z i))) +
          dist (boxSum s fun i => w.A.reduceFiltration P ((J i).Y (Z i)))
            (boxSum s fun i => w.coneImpl P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.A.reduceFiltration P ((J i).Y (Z i))) (w.coneImpl P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (distBound_7 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        refine hn i hi (E (e i)) ⟨hHyx (e i), ?_⟩
        rw [← hV i hi]
        exact hEV (e i)
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith

theorem PairMemDomUpperData.SubmoduleZModCondition.g {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ}
    {x : w.A.M.F} (h : w.SubmoduleZModCondition sc a V x) (ha : ∀ α, MeasurableCondition sc.n (a α)) (hV : ∀ α, Loc (V α)) (g : mixedRenamingGroup) :
    w.SubmoduleZModCondition sc a (fun α => moveVar g (V α)) (g • x) := by
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, hy.g w.bGt g, ?_⟩, ?_⟩
  · rw [(actIndEq g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) hM le_rfl ?_
    intro P _ hQ E hE hEV
    have hHyx : ∀ α, IsUniformLocal (E α) := evalAddMonoidHomZMod hE
    set E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n) := fun α => moveVar g⁻¹ (E α) with matrixDep_18
    have hEImpl : IsUniformLocal fun ω α => E' α ω := hE.locInProof g⁻¹
    have hgEImpl : ∀ α, moveVar g (E' α) = E α := fun α => ExportDependsOnTheory.zIdentity_4 g (E α)
    have hByIdentity_25 : ∀ α, eventProbability (fun ω => E' α ω ≠ submoduleInProof_2 _ (V α) ω) ≤ sc.τ := by
      intro α
      have hloc : Loc (fun ω => E' α ω ≠ submoduleInProof_2 _ (V α) ω) :=
        (Loc.evalEqZero ((hHyx α).1.locInProof g⁻¹) ((hV α).comp fun v : ℤ => (v : ZMod ((P : ℕ) ^ sc.n)))).comp
          fun p => p.1 ≠ p.2
      rw [← locIdentity_2 g hloc]
      have e1 : moveVar g (fun ω => E' α ω ≠ submoduleInProof_2 _ (V α) ω) = fun ω => moveVar g (E' α) ω ≠ submoduleInProof_2 _ (moveVar g (V α)) ω := rfl
      rw [e1, hgEImpl α]
      exact hEV α
    have h1 := hQ E' hEImpl hByIdentity_25
    have hcone : ∀ α, w.coneImpl P sc.n (a α) (E α) = g • w.coneImpl P sc.n (a α) (E' α) := by
      intro α
      simp only [PairMemDomUpperData.coneImpl]
      split_ifs with h7
      · rw [← (w.core P).submoduleLocEq g, (ZeroFreeHalfPlane.Cone.spanRange_4 (w.sys P h7) (ha α)).eqv g (E' α) ((hHyx α).locInProof g⁻¹), hgEImpl α]
      · exact (valueEqZero_4 g).symm
    have prodMulDistribHprod : (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α)) =
        g • boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E' α) := by
      rw [spanIdentity_2]; simp only [hcone]
    rw [resIdentity_7 P g x, prodMulDistribHprod, _root_.dist_smul]
    exact h1

theorem PairMemDomUpperData.SubmoduleZModCondition.filterLeDist {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    {V V' : σ → MixedSampleSpace → ℤ} {x x' : w.A.M.F} (h : w.SubmoduleZModCondition sc a V x) (h' : w.SubmoduleZModCondition sc a V' x')
    (hVV : ∀ α, eventProbability (fun ω => V α ω ≠ V' α ω) ≤ sc.τ / 2)
    (expIdentityBound : ∀ P ∈ sc.ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) ∧
      ∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (V α) ω) ≤ sc.τ / 4) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.valuePos_2
  have he := sc.valuePos
  have key : sc.ω.EvalGtNcardCondition (1 / 10 + 1 / 10) fun P => dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') ≤ 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hE, hEV⟩ := expIdentityBound P hP
    have h1 := hx E hE fun α => (hEV α).trans (by linarith)
    have h2 := hx' E hE fun α => (submoduleBound_26 (E α) (V α) (V' α)).trans (by linarith [hEV α, hVV α])
    calc dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x')
        ≤ dist (w.A.reduceFiltration P x) (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α)) +
            dist (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α)) (w.A.reduceFiltration P x') := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 (by rw [dist_comm]; exact h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.tEqLeSelfPowLe; have := sc.maxBound; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.distLeSqrt hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω key
    (by have := cardStrictBound sc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end ZeroFreeHalfPlane
