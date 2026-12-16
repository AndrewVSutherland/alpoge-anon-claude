module

public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private def DependentEqnMvPolynomialDependent.dependentEqn_2 {ι : Type} [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)
    (D : MvPolynomial ι ℤ) : DependentEqnMvPolynomialDependent ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  hMatrixDivisibility := V.hMatrixDivisibility.mul_right D

private theorem DependentEqnMvPolynomialDependent.dependentEqn_6 {ι : Type} [DecidableEq ι]
    {V : DependentEqnMvPolynomialDependent ι} (hV : V.DependentCondition) (D : MvPolynomial ι ℤ) :
    (V.dependentEqn_2 D).DependentCondition := by
  obtain ⟨d⟩ := hV
  exact ⟨⟨d.towerImpl, d.zMembership_3, d.degree, d.degree_pos, d.leading, d.remainder, d.hEqnEqLeading,
    d.hRemainderLtDegree, d.hVarsEqTower, d.hVNotMemDependent, d.denominator, d.hVNotMemDependent_2,
    d.aevalDistinct_3, d.dependentTower, d.hTowerDistinct, d.discriminant, d.hVNotMemDependent_3,
    d.gcdAInProof, d.gcdBGcdA, d.normIdentity_2, d.hLeadingDivisibility.mul_right D,
    d.hDenominatorDivisibility.mul_right D, d.hDiscriminantDivisibility.mul_right D⟩⟩

private theorem arithmeticLeTotalDegree {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, Arithmetic.intLogHeight (z l) ≤ B) :
    Arithmetic.intLogHeight (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with hBallIdentity_2
  have hE1 : 1 ≤ E := Real.one_le_exp hB
  have hEIdentity_2 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold Arithmetic.intLogHeight at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have hmonImpl : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hEIdentity_2 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ hE1 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmonImpl m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hWittVectorGt : 1 ≤ E ^ D := one_le_pow₀ hE1
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold Arithmetic.intLogHeight
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hBallIdentity_2, Real.log_exp]
        ring

private theorem expBound_17 {x : ℤ} {B : ℝ} (h : Arithmetic.intLogHeight x ≤ B) :
    |(x : ℝ)| ≤ Real.exp B := by
  have hpos : 0 < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (Real.log (max 1 |(x : ℝ)|)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem arithmeticBound (x y : ℤ) : Arithmetic.intLogHeight (x * y) ≤ Arithmetic.intLogHeight x + Arithmetic.intLogHeight y := by
  unfold Arithmetic.intLogHeight
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem arithmeticLeLog_7 {ι : Type} [Fintype ι] (c z : ι → ℤ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : ∀ l, |(c l : ℝ)| ≤ A) (hz : ∀ l, Arithmetic.intLogHeight (z l) ≤ B) :
    Arithmetic.intLogHeight (∑ l, c l * z l) ≤ B + Real.log (1 + Fintype.card ι * A) := by
  set E := Real.exp B with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hB
  have habs : |((∑ l, c l * z l : ℤ) : ℝ)| ≤ Fintype.card ι * A * E := by
    push_cast
    calc |∑ l, (c l : ℝ) * z l| ≤ ∑ l, |(c l : ℝ) * z l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : ι, A * E := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hc l) (expBound_17 (hz l)) (abs_nonneg _) hA
      _ = Fintype.card ι * A * E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hCNotMemAdjoin : 0 ≤ (Fintype.card ι : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA
  have hmax : max 1 |((∑ l, c l * z l : ℤ) : ℝ)| ≤ (1 + Fintype.card ι * A) * E :=
    max_le (by nlinarith) (by nlinarith)
  unfold Arithmetic.intLogHeight
  calc Real.log (max 1 |((∑ l, c l * z l : ℤ) : ℝ)|)
        ≤ Real.log ((1 + Fintype.card ι * A) * E) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = B + Real.log (1 + Fintype.card ι * A) := by
        rw [Real.log_mul (by positivity) (by positivity), hE, Real.log_exp]; ring

private theorem supportLeTotalDegree {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {d : ℕ}
    (hd : F.totalDegree ≤ d) : F.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ F.support, ∀ i, m i ≤ d := fun m hm i =>
    (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree F i).trans hd)
  calc F.support.card ≤ (Finset.univ : Finset (σ → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn (fun m i => ⟨min (m i) d, by omega⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    _ = (d + 1) ^ Fintype.card σ := by simp
  intro m hm m' hm' h
  ext i
  have hi := congrArg (fun f : σ → Fin (d + 1) => ((f i : Fin (d + 1)) : ℕ)) h
  simp only at hi
  have h1 := hle m (Finset.mem_coe.1 hm) i
  have h2 := hle m' (Finset.mem_coe.1 hm') i
  omega

private theorem supportLePow_5 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {s : ℕ}
    (hσ : Fintype.card σ ≤ s) (hd : F.totalDegree ≤ s) (hc : ∀ a, |F.coeff a| ≤ s) :
    ∑ m ∈ F.support, |F.coeff m| ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
  calc ∑ m ∈ F.support, |F.coeff m| ≤ F.support.card • (s : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ => hc m
    _ ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]
      have h1 := supportLeTotalDegree F hd
      have h2 : (s + 1) ^ Fintype.card σ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (by omega) hσ
      have h3 : F.support.card * s ≤ (s + 1) ^ s * s := Nat.mul_le_mul_right _ (h1.trans h2)
      exact_mod_cast h3

private theorem coeffSupport {σ : Type} (F G : MvPolynomial σ ℤ) {B : ℤ}
    (hG : ∀ c, |G.coeff c| ≤ B) (a : σ →₀ ℕ) :
    |(F * G).coeff a| ≤ (∑ m ∈ F.support, |F.coeff m|) * B := by
  classical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hG 0)
  conv_lhs => rw [F.as_sum, Finset.sum_mul, coeff_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [coeff_monomial_mul']
  split_ifs
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hB

private theorem renameCoeff {ι : Type} (D : MvPolynomial ι ℤ) {B : ℤ}
    (hD : ∀ a, |D.coeff a| ≤ B) (hB : 0 ≤ B) (a : Option ι →₀ ℕ) :
    |(rename some D).coeff a| ≤ B := by
  classical
  by_cases h : ∃ u : ι →₀ ℕ, u.mapDomain some = a
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain some (Option.some_injective ι)]
    exact hD u
  · rw [coeff_rename_eq_zero some D a fun u hu => (h ⟨u, hu⟩).elim, abs_zero]
    exact hB

private theorem aevalEqEval_30 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem isUnitAeval {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : Pt p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem depBound {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : idealMvPowerSeries K dep} (hF : F ∈ submoduleDep p dep K ω γ) :
    F ∈ submoduleDep p dep K ω γ' := by
  rw [submoduleDep, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show asIdealEqP p ω m ≤ γ from hF hm).trans h

private theorem aevalIdentityIdentity_52 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : elimInr (fun _ : ι => 2), v.1 = (l, 0) ∧
      (aevalIdentity p (fun _ : ι => 2) K l).coeff 0 = (X v : idealMvPowerSeries K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [aevalIdentity, WittVector.coeff_mk]⟩

private theorem coeffIdentity_8 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : Pt p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (grpOver p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, hvImpl, hu⟩ := aevalIdentityIdentity_52 (p := p) (K := K) l
  rw [grpOver, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, hvImpl]

private def elimInr_82 {ι : Type} (v : elimInr (fun _ : ι => 2)) : elimInr (fun _ : Option ι => 2) :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem injectiveInProof_217 {ι : Type} : Function.Injective (elimInr_82 (ι := ι)) := by
  intro v w h
  have h1 := congrArg (fun x : elimInr (fun _ : Option ι => 2) => x.1) h
  simp only [elimInr_82, Prod.mk.injEq, Option.some.injEq] at h1
  exact Subtype.ext (Prod.ext h1.1 h1.2)

private theorem renameIdentity_42 {p : ℕ} {ι K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (x : Pt p (Option ι) S) (P : idealMvPowerSeries K (fun _ : ι => 2)) :
    ev K (fun _ : Option ι => 2) x (rename elimInr_82 P) =
      ev K (fun _ : ι => 2) (fun l => x (some l)) P := by
  rw [ev, ev, aeval_rename]
  rfl

private theorem renameMembership_3 {p : ℕ} {ι K : Type} [CommRing K] {ω : ι → ℝ}
    {ω' : Option ι → ℝ} (hω : ∀ l, ω' (some l) = ω l) {γ : ℝ} {P : idealMvPowerSeries K (fun _ : ι => 2)}
    (hP : P ∈ submoduleDep p _ K ω γ) : rename elimInr_82 P ∈ submoduleDep p (fun _ : Option ι => 2) K ω' γ := by
  classical
  rw [submoduleDep, mem_restrictSupport_iff] at hP ⊢
  intro m hm
  rw [Finset.mem_coe, support_rename_of_injective injectiveInProof_217] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  have h : asIdealEqP p ω m₀ ≤ γ := hP (Finset.mem_coe.mpr hm₀)
  change asIdealEqP p ω' (Finsupp.mapDomain elimInr_82 m₀) ≤ γ
  convert h using 1
  simp only [asIdealEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun v _ => ?_
    change _ • (ω' (some v.1.1) * _) = _
    rw [hω]
    rfl
  · intro v
    simp
  · intro v a b
    simp [add_smul]

private def arithmeticAbelianHeights_227 (s' : ℕ → ℕ) (N : ℕ) : ℕ :=
  N + s' N + (s' N + 1) ^ s' N * s' N * (N + 1)

private theorem addGt_111 {J₀ : ℕ → ℕ → ℕ} {m s' : ℕ → ℕ} (hL : EvalEqnCondition_2 J₀)
    (hS : MvPolynomialRenameCondition_3 m s') :
    MvPolynomialTotalDegreeCondition_28 (fun N n => J₀ (arithmeticAbelianHeights_227 s' N) n + 8 * (N * s' N + 1)) := by
  intro ι κ _ _ _ ρ D N k n hρ hNatDegreeIdentity_6 hsuccInProof_2 hk0Impl hkN J z τ u γ M hJImpl hz hNormIdentity_2 hzu hγ hM hclosedInProof_2 hNormBound_4 H
  classical
  have hJ' : (((J₀ (arithmeticAbelianHeights_227 s' N) n + 8 * (N * s' N + 1) : ℕ)) : ℝ) ≤ J := hJImpl
  push_cast at hJ'
  obtain ⟨V, c, hV, hVmemImpl, hHVmem⟩ := hS ι κ ρ N hρ
  obtain ⟨t, logIdentity_2, hLogIdentity_411⟩ := hHVmem ℚ (fun l => (z l : ℚ)) fun j => by
    rw [aevalEqEval_30, hNormIdentity_2 j, Int.cast_zero]
  set ζ : Option ι → ℤ := fun o => o.elim (∑ l, c t l * z l) z with hζ
  have hptImpl : ∀ F : MvPolynomial (Option ι) ℤ,
      aeval (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) F = ((eval ζ F : ℤ) : ℚ) := by
    intro F
    have hfunImpl : (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) = fun o => ((ζ o : ℤ) : ℚ) := by
      funext o
      cases o <;> simp [hζ]
    rw [hfunImpl]
    exact aevalEqEval_30 ζ F
  have heq : ∀ i, eval ζ ((V t).eqn i) = 0 := by
    intro i
    have h := logIdentity_2 i
    simp only [hptImpl] at h
    exact_mod_cast h
  have hΔ : eval ζ (V t).Δ ≠ 0 := by
    intro h0
    apply hLogIdentity_411
    simp only [hptImpl, h0, Int.cast_zero]
  obtain ⟨hprim, ⟨hCardFrame, heqs, hTotalDegreeLePow_2, hHprim_2⟩, hc⟩ := hV t
  set s := s' N with hs
  set A := (s + 1) ^ s * s with hA
  set V' := (V t).dependentEqn_2 (rename some D) with hV'
  set k' := k + s + A with hk'
  set M' := M * eval ζ (V t).Δ with hM'
  set τ' : Option ι → ℝ := fun o => o.elim (1 / 4) τ with hτ'
  have hSdef : arithmeticAbelianHeights_227 s' N = N + s + A * (N + 1) := rfl
  have hA1 : A ≤ A * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hA2 : A * N ≤ A * (N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
  have hsS : s ≤ arithmeticAbelianHeights_227 s' N := by rw [hSdef]; omega
  have hMemFilterIdentity_12 : k' ≤ arithmeticAbelianHeights_227 s' N := by rw [hSdef]; omega
  have hAddEqHSdef : s + N ≤ arithmeticAbelianHeights_227 s' N := by rw [hSdef]; omega
  have hMulEqHSdef : A * N ≤ arithmeticAbelianHeights_227 s' N := by rw [hSdef]; omega
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hJ₀ : (J₀ (arithmeticAbelianHeights_227 s' N) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((N : ℝ) * s + 1) := by positivity
    linarith
  have hPowEqLeSelfPow_3 : 8 * ((N : ℝ) * s + 1) ≤ J := by
    have : (0 : ℝ) ≤ J₀ (arithmeticAbelianHeights_227 s' N) n := Nat.cast_nonneg _
    linarith
  have hNsImpl : (0 : ℝ) ≤ N * s := mul_nonneg inlInr hs0
  have hJ1 : 1 ≤ J := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have hzJ : ∀ l, Arithmetic.intLogHeight (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 hJ0Impl
    linarith [(hz l).1]
  have hlinImpl : Arithmetic.intLogHeight (∑ l, c t l * z l) ≤ 1 / 4 * J := by
    have h := arithmeticLeLog_7 (c t) z (A := s) (B := J / 8) hs0 (by linarith)
      (fun l => by have := hc l; exact_mod_cast this) hzJ
    have hcard : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hρ.1
    have hcs : (Fintype.card ι : ℝ) * s ≤ N * s := mul_le_mul_of_nonneg_right hcard hs0
    have differentiableOnEqExp : Real.log (1 + Fintype.card ι * s) ≤ Fintype.card ι * s := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + Fintype.card ι * s by positivity)
      linarith
    linarith
  have hIsPrimitiveRootEqPowOfCoprime_2 : ∀ o, Arithmetic.intLogHeight (ζ o) ≤ τ' o * J ∧ 0 ≤ τ' o ∧ τ' o ≤ 1 / 4 := by
    intro o
    cases o with
    | none => exact ⟨hlinImpl, show (0 : ℝ) ≤ 1 / 4 by norm_num, le_rfl⟩
    | some l => exact ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  have hArithmeticIdentity_4 : ∀ o, Arithmetic.intLogHeight (ζ o) ≤ J / 4 := fun o => by
    obtain ⟨h1, -, h3⟩ := hIsPrimitiveRootEqPowOfCoprime_2 o
    have := mul_le_mul_of_nonneg_right h3 hJ0Impl
    linarith
  have hHsucc_4 := supportLePow_5 (V t).Δ hCardFrame hTotalDegreeLePow_2 hHprim_2
  have hByIdentity_756 : V'.CardEqnCondition (arithmeticAbelianHeights_227 s' N) := by
    refine ⟨hCardFrame.trans hsS, fun i => ⟨(heqs i).1.trans hsS,
      fun a => ((heqs i).2 a).trans (by exact_mod_cast hsS)⟩, ?_, ?_⟩
    · calc ((V t).Δ * rename some D).totalDegree
          ≤ (V t).Δ.totalDegree + (rename some D).totalDegree := totalDegree_mul _ _
        _ ≤ s + N := add_le_add hTotalDegreeLePow_2 ((totalDegree_rename_le _ _).trans hNatDegreeIdentity_6)
        _ ≤ _ := hAddEqHSdef
    · intro a
      calc |((V t).Δ * rename some D).coeff a|
          ≤ (∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m|) * N :=
            coeffSupport _ _ (renameCoeff D hsuccInProof_2 (Nat.cast_nonneg _)) a
        _ ≤ (A : ℤ) * N := mul_le_mul_of_nonneg_right hHsucc_4 (Nat.cast_nonneg _)
        _ ≤ arithmeticAbelianHeights_227 s' N := by exact_mod_cast hMulEqHSdef
  have hArithmeticLeAdd : Arithmetic.intLogHeight (eval ζ (V t).Δ) ≤ (s + A) * J := by
    have h := arithmeticLeTotalDegree (V t).Δ ζ (J / 4) (by linarith) hArithmeticIdentity_4
    have hMinEqCard : ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| ≤ A := by
      have : ((∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m| : ℤ) : ℝ) ≤ ((A : ℤ) : ℝ) := by
        exact_mod_cast hHsucc_4
      push_cast at this
      exact this
    have h0 : 0 ≤ ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have differentiableOnEqExp : Real.log (1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)|) ≤ A := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| by linarith)
      linarith
    have hdegImpl : ((V t).Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hTotalDegreeLePow_2
    have e1 : ((V t).Δ.totalDegree : ℝ) * (J / 4) ≤ s * (J / 4) :=
      mul_le_mul_of_nonneg_right hdegImpl (by linarith)
    have e2 : (s : ℝ) * (J / 4) ≤ s * J := mul_le_mul_of_nonneg_left (by linarith) hs0
    have e3Impl : (A : ℝ) ≤ A * J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
    nlinarith
  have hHkIdentity : (k' : ℝ) = k + s + A := by rw [hk']; push_cast; ring
  have hNormEqBy_4 : Arithmetic.intLogHeight M' ≤ (k' : ℝ) * J := by
    have := arithmeticBound M (eval ζ (V t).Δ)
    rw [hHkIdentity]
    nlinarith
  have hValueNonneg_63 : M' ≠ 0 := mul_ne_zero hM hΔ
  have hdvd : eval ζ V'.Δ ∣ M' := by
    change eval ζ ((V t).Δ * rename some D) ∣ M * eval ζ (V t).Δ
    rw [eval_mul, eval_rename, mul_comm M]
    exact mul_dvd_mul_left _ hclosedInProof_2
  have key := hL (Option ι) V' (arithmeticAbelianHeights_227 s' N) k' n
    (DependentEqnMvPolynomialDependent.dependentEqn_6 hprim _) hByIdentity_756 (by omega) hMemFilterIdentity_12 J ζ τ' (some u) γ M'
    hJ₀ hIsPrimitiveRootEqPowOfCoprime_2 heq hzu hγ hValueNonneg_63 hdvd hNormEqBy_4 ?_
  · exact key
  intro p _ hp hSlashAction
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have hPDvdM : ¬ (p : ℤ) ∣ M := fun h => hSlashAction (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, hPMemSubmoduleDep, hPz, hPR⟩ := H p hkp hPDvdM
  have hkkImpl : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨rename elimInr_82 P, rename elimInr_82 R,
    renameMembership_3 (fun _ => rfl) (depBound hkkImpl hP1),
    renameMembership_3 (fun _ => rfl) (depBound hkkImpl hR1),
    renameMembership_3 (fun _ => rfl) hPMemSubmoduleDep, ?_, ?_⟩
  · rw [renameIdentity_42]
    exact hPz
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  obtain ⟨hXEqDivMulCancel, hxu⟩ := hx
  have hIsUnitEqHxu : IsUnit ((aeval x ((V t).Δ * rename some D)).coeff 0) := hxu
  have hMvPolynomialEqBy_7 : aeval x (V t).Δ ≠ 0 := by
    intro h0
    have := isUnitAeval (dvd_mul_right (V t).Δ _) x hIsUnitEqHxu
    rw [h0, WittVector.zero_coeff] at this
    exact not_isUnit_zero this
  have hDx : IsUnit ((aeval (fun l => x (some l)) D).coeff 0) := by
    have := isUnitAeval (dvd_mul_left (rename some D) (V t).Δ) x hIsUnitEqHxu
    rw [aeval_rename] at this
    exact this
  have aevalInProof_83 : ∀ j, aeval (fun l => x (some l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range (V t).eqn) ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hXEqDivMulCancel i))
    have h0 : aeval x ((V t).Δ * rename some (ρ j)) = 0 := RingHom.mem_ker.mp (hle (hVmemImpl t j))
    rw [map_mul, aeval_rename] at h0
    exact (mul_eq_zero.mp h0).resolve_left hMvPolynomialEqBy_7
  have hidImpl := hPR S (fun l => x (some l)) aevalInProof_83 hDx
  rw [renameIdentity_42, map_mul, coeffIdentity_8, renameIdentity_42, hidImpl, map_mul, coeffIdentity_8]

theorem addGtComputable : ComputableConditionCondition_16 := by
  rintro ⟨J₀, hsuccInProof, hL⟩ ⟨m, s', -, hsuccInProof_3, hS⟩
  refine ⟨fun N n => J₀ (arithmeticAbelianHeights_227 s' N) n + 8 * (N * s' N + 1), ?_, addGt_111 hL hS⟩
  have haddImpl : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hpowImpl : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hsucc : Computable fun N : ℕ => N + 1 := haddImpl.comp Computable.id (Computable.const 1)
  have h1 : Computable fun N => N + s' N := haddImpl.comp Computable.id hsuccInProof_3
  have h2 : Computable fun N => (s' N + 1) ^ s' N := hpowImpl.comp (hsucc.comp hsuccInProof_3) hsuccInProof_3
  have h3 : Computable fun N => (s' N + 1) ^ s' N * s' N * (N + 1) :=
    hmul.comp (hmul.comp h2 hsuccInProof_3) hsucc
  have hsize : Computable (arithmeticAbelianHeights_227 s') := haddImpl.comp h1 h3
  have h4 : Computable fun N => 8 * (N * s' N + 1) :=
    hmul.comp (Computable.const 8) (hsucc.comp (hmul.comp Computable.id hsuccInProof_3))
  exact haddImpl.comp (hsuccInProof.comp (hsize.comp Computable.fst) Computable.snd) (h4.comp Computable.fst)

end Arithmetic.AbelianHeights
