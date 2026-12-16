import P.TranscendenceValuations.UltraproductPlaces.RepLimsupCongr
import P.TranscendenceValuations.UltraproductPlaces.Trans
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

theorem EvenAevalIdentityValuationData.aevalMemK_3 {ι : Type} (K : IntermediateField ℚ AlgebraicClosureCarrier) (P : MvPolynomial ι AlgebraicClosureCarrier)
    (y : ι → AlgebraicClosureCarrier) (hP : ∀ α, P.coeff α ∈ K) (hy : ∀ i, y i ∈ K) : aeval y P ∈ K := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (by simpa using hP d) (prod_mem fun i _ => pow_mem (hy i) _)

theorem EvenAevalIdentityValuationData.finiteDimensionalEqCoeff (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x : S.ι → AlgebraicClosureCarrier) : ∃ K : IntermediateField ℚ AlgebraicClosureCarrier, FiniteDimensional ℚ K ∧
    (∀ n i, S.eNNRealIdentity^[n] x i ∈ K) ∧ (∀ i α, (S.F i).coeff α ∈ K) ∧
    ∃ s : Finset S.R, Ideal.span (s : Set S.R) = S.I ∧ ∀ P ∈ s, ∀ α, P.coeff α ∈ K := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.I : S.I.FG)
  set T : Set AlgebraicClosureCarrier := (Set.range x ∪ ⋃ i, ((S.F i).coeffs : Set AlgebraicClosureCarrier)) ∪ ⋃ P ∈ s, (P.coeffs : Set AlgebraicClosureCarrier)
  have hfin : T.Finite := ((Set.finite_range x).union (Set.finite_iUnion fun i => (S.F i).coeffs.finite_toSet)).union
    (s.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet)
  have : Finite T := hfin.to_subtype
  have hcoeff : ∀ P : S.R, (P.coeffs : Set AlgebraicClosureCarrier) ⊆ T → ∀ α, P.coeff α ∈ adjoin ℚ T := by
    intro P hP α
    by_cases h : P.coeff α = 0
    · rw [h]; exact zero_mem _
    · exact subset_adjoin ℚ T (hP (P.coeff_mem_coeffs α h))
  have hF : ∀ i α, (S.F i).coeff α ∈ adjoin ℚ T := fun i => hcoeff _ fun a ha =>
    Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩))
  refine ⟨adjoin ℚ T, finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
    ?_, hF, s, hs, fun P hP => hcoeff _ fun a ha => Set.mem_union_right _ (Set.mem_biUnion hP ha)⟩
  intro n
  induction n with
  | zero => exact fun i => subset_adjoin ℚ T (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact EvenAevalIdentityValuationData.aevalMemK_3 _ _ _ (hF i) ih
theorem EvenAevalIdentityValuationData.filterLeC_7 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (σ : UltrafilterTendstoAtTopRepData) (y : σ.I → S.ι → AlgebraicClosureCarrier) (subringInProof_508 : ∀ i, S.subringInProof_3 (y i))
    (hy0 : ∀ i, y i ≠ 0) : ∃ C : ℝ, ∀ᶠ i in (σ.U : Filter σ.I), |affineHeightImpl (S.eNNRealIdentity (y i)) - S.d * affineHeightImpl (y i)| ≤ C := by
  let Y : S.ι → σ.Q := fun j => ((fun i => y i j : σ.I → AlgebraicClosureCarrier) : σ.Q)
  have hRepIdentity_7 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (Y j) i) = y i := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.repIdentity_4 (fun i => y i j)] with i hi
    funext j
    exact hi j
  have hzeroImpl : ∀ a : σ.Q, (∀ᶠ i in (σ.U : Filter σ.I), σ.rep a i = 0) → a = 0 := by
    intro a ha
    obtain ⟨i, hi, h⟩ := (ha.and (σ.repIdentity_9 a 0 0 0)).exists
    exact h.2.2.2.2.2.1 hi
  have hdiscInProof_2 : S.subringInProof_3 Y := by
    intro P hP
    refine RingHom.mem_ker.2 (hzeroImpl _ ?_)
    filter_upwards [σ.repEqAeval Y P, hRepIdentity_7] with i hi hi'
    rw [hi, hi']
    exact RingHom.mem_ker.1 (subringInProof_508 i hP)
  have hRepIdentity_9 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (S.eNNRealIdentity Y j) i) = S.eNNRealIdentity (y i) := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.repEqAeval Y (S.F j), hRepIdentity_7] with i hi hi'
    funext j
    rw [show S.eNNRealIdentity Y j = aeval Y (S.F j) from rfl, hi j, hi']
    rfl
  have hY : Y ≠ 0 := by
    intro h
    obtain ⟨i, hi, hi'⟩ := ((Filter.eventually_all.2 fun j => (σ.repIdentity_9 (Y j) 0 0 0)).and hRepIdentity_7).exists
    apply hy0 i
    rw [← hi']
    funext j
    exact (hi j).2.2.2.2.2.2 (congrFun h j)
  have hvImpl := fun (O : ValuationSubring σ.Q) (hO : Over AlgebraicClosureCarrier O) => EvenAevalIdentityValuationData.inlIdentity_15 S hdiscInProof_2 O hO
  have hA : S.eNNRealIdentity Y ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, Y j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hY (funext hc)
    have hO : Over AlgebraicClosureCarrier (⊤ : ValuationSubring σ.Q) := fun _ => trivial
    have h1 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≤ valueGroupInProof ⊤ Y :=
      Finset.le_sup (f := fun i => (⊤ : ValuationSubring σ.Q).valuation (Y i)) (Finset.mem_univ j)
    have h2 : valueGroupInProof ⊤ (S.eNNRealIdentity Y) ≤ 0 := Finset.sup_le fun i _ => by simp [h]
    rw [(hvImpl ⊤ hO).1] at h2
    have h3 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≠ 0 := by simpa using hj
    have h4 : valueGroupInProof ⊤ Y ≠ 0 := fun h0 => h3 (le_antisymm (h0 ▸ h1) zero_le)
    exact pow_ne_zero _ h4 (le_antisymm h2 zero_le)
  obtain ⟨C₁, h₁⟩ := σ.affineHeightBound_5 (S.eNNRealIdentity Y) Y hA 1 S.d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (hvImpl O hO).1]
  obtain ⟨C₂, h₂⟩ := σ.affineHeightBound_5 Y (S.eNNRealIdentity Y) hY S.d 1 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (hvImpl O hO).1]
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂, hRepIdentity_7, hRepIdentity_9] with i h₁ h₂ hY' hA'
  rw [hY', hA'] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

theorem EvenAevalIdentityValuationData.affineHeightLeC (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) : ∃ C : ℝ, ∀ y, S.subringInProof_3 y → |affineHeightImpl (S.eNNRealIdentity y) - S.d * affineHeightImpl y| ≤ C := by
  set K₀ : ℝ := |affineHeightImpl (S.eNNRealIdentity (0 : S.ι → AlgebraicClosureCarrier)) - S.d * affineHeightImpl (0 : S.ι → AlgebraicClosureCarrier)|
  by_contra hNeInProof
  push Not at hNeInProof
  choose y subringInProof_508 hy using fun n : ℕ => hNeInProof (max (n : ℝ) K₀)
  have hy0 : ∀ n, y n ≠ 0 := by
    intro n h
    have := hy n
    rw [h] at this
    exact absurd this (not_lt.2 (le_max_right _ _))
  have tendstoGtHyperfilter : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  obtain ⟨C, hC⟩ := EvenAevalIdentityValuationData.filterLeC_7 S ⟨ℕ, hyperfilter ℕ, fun n => n, tendstoGtHyperfilter⟩ y subringInProof_508 hy0
  obtain ⟨n, hn, hn'⟩ := (hC.and (tendstoGtHyperfilter.eventually_ge_atTop C)).exists
  linarith [hy n, le_max_left (n : ℝ) K₀]
theorem EvenAevalIdentityValuationData.valueEqZero_1152 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) : S.eNNRealIdentity (0 : S.ι → AlgebraicClosureCarrier) = 0 := by
  funext i
  have hd : S.d ≠ 0 := by have := S.two_le; omega
  change aeval (0 : S.ι → AlgebraicClosureCarrier) (S.F i) = 0
  rw [aeval_zero, constantCoeff_eq, (S.isHomogeneousInProof i).coeff_eq_zero (by simpa using hd.symm),
    map_zero]

theorem EvenAevalIdentityValuationData.mvPolynomialDistinct_7 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x} (hx : S.OverValuationCondition_2 x) (n : ℕ) : S.eNNRealIdentity^[n] x ≠ 0 := by
  intro h0
  have hX : (X (Sum.inl ⟨0, S.pos⟩) : S.R) ∉ S.I := fun h =>
    X_ne_zero (R := AlgebraicClosureCarrier) (⟨0, S.pos⟩ : Fin S.n) (S.indep _ (by simpa using h))
  obtain ⟨j, hj⟩ := hx.2 n 1 1 _ one_pos (isHomogeneous_X _ _) hX
  apply hj
  rw [one_mul, add_comm, Function.iterate_add_apply, h0,
    Function.iterate_fixed S.valueEqZero_1152 j, eval_X, Pi.zero_apply]
theorem EvenAevalIdentityValuationData.evalIdentity_358 {R ι : Type} [CommRing R] [Fintype ι] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : R) (y : ι → R) : eval (c • y) P = c ^ m * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdegImpl : ∑ i, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem EvenAevalIdentityValuationData.powIdentity_1087 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier) (y : S.ι → AlgebraicClosureCarrier) :
    S.eNNRealIdentity (c • y) = c ^ S.d • S.eNNRealIdentity y := by
  funext i
  simp only [TwoLeIdealMvPolynomialTrdegData.eNNRealIdentity, Pi.smul_apply, smul_eq_mul]
  exact EvenAevalIdentityValuationData.evalIdentity_358 (S.isHomogeneousInProof i) c y

theorem EvenAevalIdentityValuationData.powIdentity_1050 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier) (y : S.ι → AlgebraicClosureCarrier) (k : ℕ) :
    S.eNNRealIdentity^[k] (c • y) = c ^ S.d ^ k • S.eNNRealIdentity^[k] y := by
  induction k generalizing c y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, EvenAevalIdentityValuationData.powIdentity_1087, ih, pow_succ',
      pow_mul]

theorem EvenAevalIdentityValuationData.powIdentity_833 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {z : S.ι → AlgebraicClosureCarrier} {p : ℕ} {t : AlgebraicClosureCarrier}
    (h : S.eNNRealIdentity^[p] z = t • z) (j : ℕ) : ∃ s : AlgebraicClosureCarrier, S.eNNRealIdentity^[p * j] z = s • z := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ^ S.d ^ p * t, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hs, EvenAevalIdentityValuationData.powIdentity_1050, h, smul_smul]

theorem EvenAevalIdentityValuationData.qNeIsHomogeneous_3 {n : ℕ} (hn : 1 < n) (w : Fin n → AlgebraicClosureCarrier) :
    ∃ Q : MvPolynomial (Fin n) AlgebraicClosureCarrier, Q ≠ 0 ∧ Q.IsHomogeneous 1 ∧ eval w Q = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hNeInProof : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hw : w i₀ = 0
  · exact ⟨X i₀, X_ne_zero i₀, isHomogeneous_X AlgebraicClosureCarrier i₀, by simpa using hw⟩
  · refine ⟨C (w i₁) * X i₀ - C (w i₀) * X i₁, ?_, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _),
      by simp; ring⟩
    intro hQ
    have := congrArg (eval (Pi.single i₁ 1)) hQ
    simp [hNeInProof] at this
    exact hw this

theorem EvenAevalIdentityValuationData.powDistinct_16 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x} (hx : S.OverValuationCondition_2 x) (hn : 1 < S.n) {m n : ℕ} (h : m ≠ n) (c : AlgebraicClosureCarrier) :
    S.eNNRealIdentity^[m] x ≠ c • S.eNNRealIdentity^[n] x := by
  intro hmn
  obtain ⟨a, p, t, hp, hat⟩ : ∃ a p : ℕ, ∃ t : AlgebraicClosureCarrier, 0 < p ∧ S.eNNRealIdentity^[p] (S.eNNRealIdentity^[a] x) = t • S.eNNRealIdentity^[a] x := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hc : c ≠ 0 := by
        rintro rfl
        exact S.mvPolynomialDistinct_7 hx m (by simpa using hmn)
      refine ⟨m, n - m, c⁻¹, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · refine ⟨n, m - n, c, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]
  obtain ⟨Q, hAevalGtElim, hQ1Impl, hQz⟩ := EvenAevalIdentityValuationData.qNeIsHomogeneous_3 hn fun i => S.eNNRealIdentity^[a] x (.inl i)
  have hP1 : (rename Sum.inl Q : S.R).IsHomogeneous 1 := hQ1Impl.rename_isHomogeneous
  have qParamInProof_5 : (rename Sum.inl Q : S.R) ∉ S.I := fun hP => hAevalGtElim (S.indep Q hP)
  obtain ⟨j, hj⟩ := hx.2 a p 1 _ hp hP1 qParamInProof_5
  obtain ⟨s, hs⟩ := S.powIdentity_833 hat j
  apply hj
  rw [add_comm, Function.iterate_add_apply, hs, EvenAevalIdentityValuationData.evalIdentity_358 hP1, eval_rename]
  simp [Function.comp_def, hQz]
theorem EvenAevalIdentityValuationData.subringInProof_491 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x : S.ι → AlgebraicClosureCarrier} (hx : S.subringInProof_3 x) (n : ℕ) :
    S.subringInProof_3 (S.eNNRealIdentity^[n] x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro P hP
    change aeval (fun i => aeval (S.eNNRealIdentity^[n] x) (S.F i)) P = 0
    rw [← aeval_bind₁]
    exact ih (S.maps P hP)

open Height in
theorem EvenAevalIdentityValuationData.mDistinct_4 {ι : Type} [Fintype ι] (K : modularFormCard) (y : ℕ → ι → AlgebraicClosureCarrier)
    (hK : ∀ n i, y n i ∈ K.F) (h0 : ∀ n, y n ≠ 0) (B : ℝ) (hB : ∀ n, affineHeightImpl (y n) ≤ B) :
    ∃ m n, m ≠ n ∧ ∃ c : AlgebraicClosureCarrier, y m = c • y n := by
  set y' : ℕ → ι → K.F := fun n i => ⟨y n i, hK n i⟩ with hy'
  have hpos : (0 : ℝ) < Module.finrank ℚ K.F := by
    have := K.fin
    exact_mod_cast Module.finrank_pos
  have differentiableOnEqExp : ∀ n, logHeight (y' n) ≤ B * Module.finrank ℚ K.F := by
    intro n
    have h := affineHeightEqLogHeight_2 K (y' n)
    have h' : affineHeightImpl (fun i => ((y' n i : K.F) : AlgebraicClosureCarrier)) = affineHeightImpl (y n) := rfl
    have hb := hB n
    rw [← h', h, div_le_iff₀ hpos] at hb
    exact hb
  have hi : ∀ n, ∃ i, y n i ≠ 0 := fun n => Function.ne_iff.1 (h0 n)
  choose i hi using hi
  set z : ℕ → ι → K.F := fun n j => y' n j / y' n (i n) with hz
  have hzt : ∀ n, z n ∈ Set.pi Set.univ fun _ => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F} := by
    intro n j _
    change logHeight₁ (y' n j / y' n (i n)) ≤ _
    rw [logHeight₁_div_eq_logHeight]
    have hc : ![y' n j, y' n (i n)] = y' n ∘ ![j, i n] := by
      funext k
      fin_cases k <;> rfl
    rw [hc]
    exact (logHeight_comp_le _ _).trans (differentiableOnEqExp n)
  have hfin := Set.Finite.pi (t := fun (_ : ι) => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F})
    fun _ => NumberField.finite_setOfPred_logHeight₁_le K.F _
  obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hzt hfin
  refine ⟨m, n, hmn.ne, y m (i m) / y n (i n), ?_⟩
  funext j
  have hj := congrArg (fun w : ι → K.F => ((w j : K.F) : AlgebraicClosureCarrier)) he
  simp only [hz, hy', IntermediateField.coe_div] at hj
  have hm := hi m
  have hn := hi n
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at hj ⊢
  linear_combination hj

theorem EvenAevalIdentityValuationData.atTopPos_2 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x} (hx : S.OverValuationCondition_2 x) (hn : 1 < S.n) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, c * S.d ^ n ≤ affineHeightImpl (S.eNNRealIdentity^[n] x) ∧ affineHeightImpl (S.eNNRealIdentity^[n] x) ≤ C * S.d ^ n := by
  obtain ⟨C0, hC0Impl⟩ := S.affineHeightLeC
  have hon := S.subringInProof_491 hx.1
  set h : ℕ → ℝ := fun n => affineHeightImpl (S.eNNRealIdentity^[n] x) with hh
  have hrec : ∀ n, |h (n + 1) - S.d * h n| ≤ C0 := by
    intro n
    simp only [hh, Function.iterate_succ_apply']
    exact hC0Impl _ (hon n)
  have hAbsNonnegIdentity_8 : 0 ≤ C0 := (abs_nonneg _).trans (hrec 0)
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  set B : ℝ := C0 / (S.d - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg hAbsNonnegIdentity_8 (by linarith)
  have hBd : ((S.d : ℝ) - 1) * B = C0 := by
    have hd1Impl : (S.d : ℝ) - 1 ≠ 0 := by linarith
    rw [hB, mul_div_cancel₀ _ hd1Impl]
  have up : ∀ n, h n + B ≤ (S.d : ℝ) ^ n * (h 0 + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (abs_le.1 (hrec n)).2
      have hdn : (0 : ℝ) ≤ S.d := by linarith
      calc h (n + 1) + B ≤ S.d * (h n + B) := by nlinarith
        _ ≤ S.d * ((S.d : ℝ) ^ n * (h 0 + B)) := mul_le_mul_of_nonneg_left ih hdn
        _ = (S.d : ℝ) ^ (n + 1) * (h 0 + B) := by ring
  by_cases hN : ∃ N, B < h N
  · obtain ⟨N, hN⟩ := hN
    have hDLeN : (0 : ℝ) < (S.d : ℝ) ^ N := by positivity
    refine ⟨(h N - B) / (S.d : ℝ) ^ N, h 0 + B, div_pos (by linarith) hDLeN, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n hNBound_4 => ⟨?_, ?_⟩⟩
    · have low : ∀ n, N ≤ n → (S.d : ℝ) ^ (n - N) * (h N - B) ≤ h n - B := by
        intro n hNBound_4
        induction n, hNBound_4 using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have := (abs_le.1 (hrec n)).1
          have hdn : (0 : ℝ) ≤ S.d := by linarith
          calc (S.d : ℝ) ^ (n + 1 - N) * (h N - B) = S.d * ((S.d : ℝ) ^ (n - N) * (h N - B)) := by
                rw [Nat.sub_add_comm hn, pow_succ]; ring
            _ ≤ S.d * (h n - B) := mul_le_mul_of_nonneg_left ih hdn
            _ ≤ h (n + 1) - B := by nlinarith
      have hpowImpl : (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (S.d : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hNBound_4]
      have := low n hNBound_4
      change (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n ≤ h n
      have he : (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (h N - B) := by
        rw [hpowImpl]; field_simp
      linarith
    · change h n ≤ (h 0 + B) * (S.d : ℝ) ^ n
      have := up n
      nlinarith
  · simp only [not_exists, not_lt] at hN
    exfalso
    obtain ⟨K, hKf, hK, -⟩ := S.finiteDimensionalEqCoeff x
    obtain ⟨m, n, hmn, c, hc⟩ := EvenAevalIdentityValuationData.mDistinct_4 ⟨K, hKf⟩ (fun n => S.eNNRealIdentity^[n] x)
      (fun n i => hK n i) (fun n => S.mvPolynomialDistinct_7 hx n) B hN
    exact S.powDistinct_16 hx hn hmn c hc
theorem EvenAevalIdentityValuationData.heightBound_26 {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] {d : ℕ} (hd : 2 ≤ d) (F : ι → MvPolynomial ι K) (hF : ∀ i, (F i).IsHomogeneous d) :
    ∃ B : ℝ, ∀ (z : ι → K) (n : ℕ), Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
  classical
  let G : Option ι → MvPolynomial (Option ι) K :=
    fun o => o.elim (MvPolynomial.X none ^ d) fun i => MvPolynomial.rename some (F i)
  have hG : ∀ o, (G o).IsHomogeneous d := by
    rintro (_ | i)
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · exact (hF i).rename_isHomogeneous
  have hstepImpl : ∀ y : ι → K, (fun o => MvPolynomial.eval (fun o : Option ι => o.elim 1 y) (G o)) =
      fun o : Option ι => o.elim 1 fun i => MvPolynomial.eval y (F i) := by
    intro y
    funext o
    rcases o with _ | i
    · simp [G]
    · simp only [G, Option.elim_some, MvPolynomial.eval_rename]
      rfl
  set B := Real.log (max (Height.mulHeightBound G) 1) with hBdefImpl
  have hB : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨B, fun z n => ?_⟩
  have key : ∀ n : ℕ, Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) + B ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Height.logHeight_eval_le hG
        (fun o : Option ι => o.elim 1 ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      rw [hstepImpl] at h1
      rw [Function.iterate_succ_apply', pow_succ]
      have h0 := Height.logHeight_nonneg (fun o : Option ι => o.elim 1
        ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      nlinarith
  linarith [key n]

theorem EvenAevalIdentityValuationData.affineHeightLePow_2 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x : S.ι → AlgebraicClosureCarrier) : ∃ C : ℝ, ∀ n j, affineHeightImpl ![1, S.eNNRealIdentity^[n] x j] ≤ C * S.d ^ n := by
  classical
  let c : S.ι ⊕ (Σ i, (S.F i).support) → AlgebraicClosureCarrier := Sum.elim x fun p => (S.F p.1).coeff p.2
  let K := modularFormCard.gen c
  have hx : ∀ i, x i ∈ K.F := fun i => modularFormCard.genMembership c (Sum.inl i)
  have hF : ∀ i, S.F i ∈ Set.range (MvPolynomial.map (algebraMap K.F AlgebraicClosureCarrier)) := by
    intro i
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact ⟨⟨_, modularFormCard.genMembership c (Sum.inr ⟨i, ⟨m, hm⟩⟩)⟩, rfl⟩
  choose ConjData tagInProof_11 using hF
  have hom : ∀ i, (ConjData i).IsHomogeneous S.d := by
    intro i m hm
    apply S.isHomogeneousInProof i
    rw [← tagInProof_11 i, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K.F AlgebraicClosureCarrier).injective).mpr hm
  obtain ⟨B, hB⟩ := EvenAevalIdentityValuationData.heightBound_26 S.two_le ConjData hom
  let z : S.ι → K.F := fun i => ⟨x i, hx i⟩
  have happ : ∀ y : S.ι → K.F, S.eNNRealIdentity (fun i => (y i : AlgebraicClosureCarrier)) =
      fun i => ((MvPolynomial.eval y (ConjData i) : K.F) : AlgebraicClosureCarrier) := by
    intro y
    funext i
    show MvPolynomial.aeval _ (S.F i) = _
    rw [← tagInProof_11 i, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left (algebraMap K.F AlgebraicClosureCarrier) (RingHom.id _) y (ConjData i)).symm
  have hiterImpl : ∀ n, S.eNNRealIdentity^[n] x =
      fun i => (((fun y i => MvPolynomial.eval y (ConjData i))^[n] z i : K.F) : AlgebraicClosureCarrier) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, happ]
  refine ⟨(Height.logHeight (fun o : Option S.ι => o.elim 1 z) + B) / Module.finrank ℚ K.F,
    fun n j => ?_⟩
  have hw : ![(1 : AlgebraicClosureCarrier), S.eNNRealIdentity^[n] x j] = fun k => ((((fun o : Option S.ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (ConjData i))^[n] z)) ∘ ![none, some j]) k : K.F) : AlgebraicClosureCarrier) := by
    rw [hiterImpl]
    funext k
    fin_cases k <;> rfl
  rw [hw, affineHeightEqLogHeight_2]
  have hr : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
  calc _ ≤ _ := Height.logHeight_comp_le _ _
    _ ≤ _ := hB z n
    _ = _ := mul_comm _ _
theorem EvenAevalIdentityValuationData.dDistinct_2 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) : D ≠ S.I := by
  rintro rfl
  obtain ⟨-, -, htrImpl⟩ := hD
  let y : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i))
  have hy : AlgebraicIndependent AlgebraicClosureCarrier y := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (aeval y : MvPolynomial (Fin S.n) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] S.R ⧸ S.I) =
        (Ideal.Quotient.mkₐ AlgebraicClosureCarrier S.I).comp (rename Sum.inl) := by
      ext i; simp [y]
    rw [hcomp, injective_iff_map_eq_zero]
    intro P hP
    exact S.indep P (Ideal.Quotient.eq_zero_iff_mem.mp hP)
  have hle := hy.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hle
  have hfin : Algebra.trdeg AlgebraicClosureCarrier (S.R ⧸ S.I) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans htrImpl.le) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at htrImpl hle
  norm_cast at htrImpl hle
  omega

theorem EvenAevalIdentityValuationData.isHomogeneousNotMem (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) (h : S.PushLamCondition D) :
    ∃ (m : ℕ) (g : S.R), g.IsHomogeneous m ∧ g ∉ S.I ∧ g ∈ D := by
  have hT : S.lamInProof := fun p hp hp0 => absurd (Nat.cast_eq_zero.mp hp0) hp.ne_zero
  have hH : Hom D := S.pushIffPush hT hD h
  obtain ⟨P, hdInProof, qParamInProof_5⟩ : ∃ P ∈ D, P ∉ S.I := by
    by_contra hc
    push Not at hc
    exact S.dDistinct_2 hD (le_antisymm (fun P hP => hc P hP) hD.2.1)
  by_contra hc
  push Not at hc
  apply qParamInProof_5
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => ?_
  by_contra hm
  exact hc m _ (homogeneousComponent_isHomogeneous m P) hm (hH P hdInProof m)

theorem EvenAevalIdentityValuationData.pushLePow (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x : S.ι → AlgebraicClosureCarrier} {D : Ideal S.R} (h : D ≤ colLeSpan AlgebraicClosureCarrier x) (j : ℕ) :
    S.push^[j] D ≤ colLeSpan AlgebraicClosureCarrier (S.eNNRealIdentity^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.pushIdentity_2]
    exact Ideal.comap_mono ih

theorem EvenAevalIdentityValuationData.evalNeZero_39 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x} (hx : S.OverValuationCondition_2 x) {D} (hD : S.IsPrimeTrdegCondition D) (h : S.PushLamCondition D) : ∃ P ∈ D, eval x P ≠ 0 := by
  have key : ∀ (y : S.ι → AlgebraicClosureCarrier) (P : S.R), (aeval y : S.R →ₐ[AlgebraicClosureCarrier] AlgebraicClosureCarrier) P = eval y P := fun _ _ => rfl
  by_contra hc
  push Not at hc
  have hle : D ≤ colLeSpan AlgebraicClosureCarrier x := fun P hP => by
    rw [colLeSpan, RingHom.mem_ker, key]
    exact hc P hP
  obtain ⟨π, hπ, hper⟩ := (S.pushIff hD).1 h
  have hfix : S.push^[π] D = D := (hper D hD).2 rfl
  obtain ⟨m, g, hg, hgIImpl, hDiscrEqOne⟩ := S.isHomogeneousNotMem hD h
  obtain ⟨j, hj⟩ := hx.2 0 π m g hπ hg hgIImpl
  rw [zero_add] at hj
  have hD' : D ≤ colLeSpan AlgebraicClosureCarrier (S.eNNRealIdentity^[π * j] x) := by
    have hitImpl := S.pushLePow hle (π * j)
    rwa [Function.iterate_mul, Function.iterate_fixed hfix] at hitImpl
  have hzeroImpl := hD' hDiscrEqOne
  rw [colLeSpan, RingHom.mem_ker, key] at hzeroImpl
  exact hj hzeroImpl

namespace UltrafilterTendstoAtTopRepData
variable (σ : UltrafilterTendstoAtTopRepData) {ι : Type} [Fintype ι]
def fixedFieldMemIcc (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x : S.ι → AlgebraicClosureCarrier) (n : σ.I → ℕ) : S.ι → σ.Q := fun j => ((fun i => S.eNNRealIdentity^[n i] x j : σ.I → AlgebraicClosureCarrier) : σ.Q)
def SubringMapsCondition (d : ℕ) (n : σ.I → ℕ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in σ.U, c * d ^ n i ≤ σ.J i ∧ σ.J i ≤ C * d ^ n i
theorem subringInProof_466 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {y : S.ι → Ω} (hy : S.subringInProof_3 y) :
    S.subringInProof_3 (S.eNNRealIdentity y) := by
  intro P hP
  have h := hy (S.maps P hP)
  rw [colLeSpan, RingHom.mem_ker, MvPolynomial.aeval_bind₁] at h
  rw [colLeSpan, RingHom.mem_ker]
  exact h

theorem subringInProof_418 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {y : S.ι → Ω} (hy : S.subringInProof_3 y)
    (m : ℕ) : S.subringInProof_3 (S.eNNRealIdentity^[m] y) := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact subringInProof_466 S ih

theorem subringInProof_269 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x} (hx : S.subringInProof_3 x) (n : σ.I → ℕ) : S.subringInProof_3 (σ.fixedFieldMemIcc S x n) := by
  intro P hP
  rw [colLeSpan, RingHom.mem_ker]
  let φ : (σ.I → AlgebraicClosureCarrier) →ₐ[AlgebraicClosureCarrier] σ.Q := { Germ.coeRingHom (σ.U : Filter σ.I) with commutes' := fun _ => rfl }
  have hφ : σ.fixedFieldMemIcc S x n = fun j => φ (fun i => S.eNNRealIdentity^[n i] x j) := rfl
  have hP0 : aeval (fun j i => S.eNNRealIdentity^[n i] x j) P = 0 := by
    funext i
    have h := subringInProof_418 S hx (n i) hP
    rw [colLeSpan, RingHom.mem_ker] at h
    have e := MvPolynomial.comp_aeval_apply (fun j i => S.eNNRealIdentity^[n i] x j) (Pi.evalAlgHom AlgebraicClosureCarrier (fun _ => AlgebraicClosureCarrier) i) P
    simpa using e.trans h
  rw [hφ, ← MvPolynomial.comp_aeval_apply, hP0, map_zero]
theorem addIdentity_375 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (n : σ.I → ℕ) : S.eNNRealIdentity (σ.fixedFieldMemIcc S x n) = σ.fixedFieldMemIcc S x fun i => n i + 1 := by
  funext j
  have key : ∀ (f : S.ι → σ.I → AlgebraicClosureCarrier) (P : MvPolynomial S.ι AlgebraicClosureCarrier),
      aeval (fun k => ((f k : σ.I → AlgebraicClosureCarrier) : σ.Q)) P = ((fun i => aeval (fun k => f k i) P : σ.I → AlgebraicClosureCarrier) : σ.Q) := by
    intro f P
    have h1 : (fun i => aeval (fun k => f k i) P) = eval₂ (Pi.constRingHom σ.I AlgebraicClosureCarrier) f P := by
      funext i
      exact (MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : σ.I => AlgebraicClosureCarrier) i)
        (Pi.constRingHom σ.I AlgebraicClosureCarrier) f P).symm
    rw [h1]
    exact (MvPolynomial.eval₂_comp_left (Germ.coeRingHom (σ.U : Filter σ.I)) (Pi.constRingHom σ.I AlgebraicClosureCarrier) f P).symm
  show aeval (fun k => ((fun i => S.eNNRealIdentity^[n i] x k : σ.I → AlgebraicClosureCarrier) : σ.Q)) (S.F j) = _
  rw [key]
  congr 1
  funext i
  rw [Function.iterate_succ_apply']
  rfl
theorem SubringMapsCondition.intermediateFieldGt {σ : UltrafilterTendstoAtTopRepData} {d : ℕ} {n : σ.I → ℕ} (h : σ.SubringMapsCondition d n) (hd : 0 < d) (u : ℕ) :
    (∀ᶠ i in σ.U, u ≤ n i) ∧ σ.SubringMapsCondition d fun i => n i - u := by
  obtain ⟨c, C, hc, logHeightLeFinrank⟩ := h
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdu : (0 : ℝ) < (d : ℝ) ^ u := pow_pos (by exact_mod_cast hd) u
  have hJImpl : ∀ᶠ i in σ.U, |C| * (d : ℝ) ^ u < σ.J i := σ.tendstoGtHyperfilter.eventually (eventually_gt_atTop _)
  have hu : ∀ᶠ i in σ.U, u ≤ n i := by
    filter_upwards [logHeightLeFinrank, hJImpl] with i hi hJi
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (d : ℝ) ^ n i ≤ (d : ℝ) ^ u := pow_le_pow_right₀ hd1Impl hlt.le
    have h2 : C * (d : ℝ) ^ n i ≤ |C| * (d : ℝ) ^ u :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    linarith [hi.2]
  refine ⟨hu, c * (d : ℝ) ^ u, C * (d : ℝ) ^ u, mul_pos hc hdu, ?_⟩
  filter_upwards [logHeightLeFinrank, hu] with i hi hui
  have e : (d : ℝ) ^ n i = (d : ℝ) ^ u * (d : ℝ) ^ (n i - u) := by
    rw [← pow_add, Nat.add_sub_cancel' hui]
  rw [e] at hi
  exact ⟨by rw [mul_assoc]; exact hi.1, by rw [mul_assoc]; exact hi.2⟩
theorem repRepIdentity (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (n : σ.I → ℕ) (h : σ.SubringMapsCondition S.d n) (j) : σ.MatrixDerivationCondition (σ.fixedFieldMemIcc S x n j) := by
  obtain ⟨K, hK, hmem, -⟩ := S.finiteDimensionalEqCoeff x
  have hrep : ∀ᶠ i in σ.U, σ.rep (σ.fixedFieldMemIcc S x n j) i = S.eNNRealIdentity^[n i] x j :=
    σ.repIdentity_4 fun i => S.eNNRealIdentity^[n i] x j
  refine ⟨⟨Module.finrank ℚ K, hrep.mono fun i hi => ?_⟩, ?_, ?_⟩
  · rw [hi]
    have hdegImpl := minpoly.natDegree_le (A := ℚ) (⟨_, hmem (n i) j⟩ : K)
    rwa [IntermediateField.minpoly_eq] at hdegImpl
  · obtain ⟨C, hC⟩ := cBound_10 K
    refine le_antisymm ?_ bot_le
    rw [hasDerivAtEqEta, limsupENNRealIdentity]
    calc σ.limsupENNReal (fun i => ENNReal.ofReal (subfieldToReal (σ.rep (σ.fixedFieldMemIcc S x n j) i)))
        ≤ σ.limsupENNReal (fun _ => ENNReal.ofReal C) := σ.limsupENNRealBound (hrep.mono fun i hi => by
          rw [hi]; exact ENNReal.ofReal_le_ofReal (hC _ (hmem _ _)))
      _ = 0 := σ.limsupENNRealEqZero ENNReal.ofReal_ne_top
  · obtain ⟨c, _, hc, hJImpl⟩ := h
    obtain ⟨C, hC⟩ := S.affineHeightLePow_2 x
    have honeImpl : ∀ᶠ i in σ.U, σ.rep 1 i = 1 :=
      (σ.repIdentity_9 1 1 1 0).mono fun i hi => by simpa using hi.2.2.2.2.1
    have hf : ∀ᶠ i in σ.U, (fun l => σ.rep (![1, σ.fixedFieldMemIcc S x n j] l) i) = ![1, S.eNNRealIdentity^[n i] x j] :=
      (honeImpl.and hrep).mono fun i hi => by
        funext l; fin_cases l <;> simp [hi.1, hi.2]
    have hle : ∀ᶠ i in σ.U,
        c * affineHeightImpl (fun l => σ.rep (![1, σ.fixedFieldMemIcc S x n j] l) i) ≤ max C 0 * σ.J i + 0 :=
      (hf.and hJImpl).mono fun i hi' => by
        obtain ⟨hi, hJi, -⟩ := hi'
        rw [hi, add_zero]
        have hd : (0 : ℝ) ≤ (S.d : ℝ) ^ n i := by positivity
        calc c * affineHeightImpl ![1, S.eNNRealIdentity^[n i] x j] ≤ c * (max C 0 * S.d ^ n i) := by
              gcongr; exact (hC _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
          _ = max C 0 * (c * S.d ^ n i) := by ring
          _ ≤ max C 0 * σ.J i := by gcongr
    have hlim := σ.eNNRealBound_3 hc.le (le_max_right C 0) hle
    rw [σ.oneIdentity_32, mul_one] at hlim
    intro htop
    change σ.mvPolynomialIffHyperfilter _ = ⊤ at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlim
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hlim)
theorem gamEqAffineHeight (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x : S.ι → AlgebraicClosureCarrier) (n : σ.I → ℕ) :
    σ.gam (σ.fixedFieldMemIcc S x n) = σ.mvPolynomialIffHyperfilter fun i => affineHeightImpl (S.eNNRealIdentity^[n i] x) := by
  have h : ∀ᶠ i in σ.U, ∀ j, σ.rep (σ.fixedFieldMemIcc S x n j) i = S.eNNRealIdentity^[n i] x j :=
    Filter.eventually_all.2 fun j => σ.repIdentity_4 (fun i => S.eNNRealIdentity^[n i] x j)
  unfold gam mvPolynomialIffHyperfilter
  refine Filter.limsup_congr (h.mono fun i hi => ?_)
  dsimp only
  rw [show (fun j => σ.rep (σ.fixedFieldMemIcc S x n j) i) = S.eNNRealIdentity^[n i] x from funext hi]
theorem existsSubring_26 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (u : ℕ) : ∃ B : ℝ, ∀ y : S.ι → AlgebraicClosureCarrier, S.subringInProof_3 y →
    |affineHeightImpl (S.eNNRealIdentity^[u] y) - (S.d : ℝ) ^ u * affineHeightImpl y| ≤ B := by
  obtain ⟨C, hC⟩ := S.affineHeightLeC
  induction u with
  | zero => exact ⟨0, fun y _ => by simp⟩
  | succ u ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨C + S.d * B, fun y hy => ?_⟩
    have hon : ∀ m : ℕ, S.subringInProof_3 (S.eNNRealIdentity^[m] y) := by
      intro m
      induction m with
      | zero => exact hy
      | succ m hm => rw [Function.iterate_succ_apply']; exact TwoLeIdealMvPolynomialTrdegData.subringInProof_3.eNNRealIdentity hm
    have h1 := hC _ (hon u)
    have h2 := hB y hy
    have hd : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
    rw [Function.iterate_succ_apply']
    calc |affineHeightImpl (S.eNNRealIdentity (S.eNNRealIdentity^[u] y)) - (S.d : ℝ) ^ (u + 1) * affineHeightImpl y|
        = |(affineHeightImpl (S.eNNRealIdentity (S.eNNRealIdentity^[u] y)) - S.d * affineHeightImpl (S.eNNRealIdentity^[u] y)) +
            S.d * (affineHeightImpl (S.eNNRealIdentity^[u] y) - (S.d : ℝ) ^ u * affineHeightImpl y)| := by ring_nf
      _ ≤ |affineHeightImpl (S.eNNRealIdentity (S.eNNRealIdentity^[u] y)) - S.d * affineHeightImpl (S.eNNRealIdentity^[u] y)| +
            |(S.d : ℝ) * (affineHeightImpl (S.eNNRealIdentity^[u] y) - (S.d : ℝ) ^ u * affineHeightImpl y)| := abs_add_le _ _
      _ ≤ C + S.d * B := by
        rw [abs_mul, abs_of_nonneg hd]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd)
theorem affineHeightPos (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x} (hx : S.OverValuationCondition_2 x) (hn : 1 < S.n) (n : σ.I → ℕ)
    (h : σ.SubringMapsCondition S.d n) : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ᶠ i in σ.U, a * σ.J i ≤ affineHeightImpl (S.eNNRealIdentity^[n i] x) ∧ affineHeightImpl (S.eNNRealIdentity^[n i] x) ≤ b * σ.J i := by
  obtain ⟨c, C, hc, hcCImpl⟩ := h
  obtain ⟨c', C', hc', hMaxIdentity_31⟩ := S.atTopPos_2 hx hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hMaxIdentity_31
  have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
  have hnN : ∀ᶠ i in σ.U, N ≤ n i := (SubringMapsCondition.intermediateFieldGt ⟨c, C, hc, hcCImpl⟩ hd N).1
  refine ⟨c' / max C 1, max (C' / c) 0, div_pos hc' (lt_of_lt_of_le one_pos (le_max_right _ _)),
    le_max_right _ _, (hcCImpl.and hnN).mono fun i ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := hN (n i) h3
  have hp : (0 : ℝ) < (S.d : ℝ) ^ n i := pow_pos (Nat.cast_pos.2 hd) _
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc c' * σ.J i ≤ c' * (max C 1 * (S.d : ℝ) ^ n i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) hc'.le
      _ = c' * (S.d : ℝ) ^ n i * max C 1 := by ring
      _ ≤ affineHeightImpl (S.eNNRealIdentity^[n i] x) * max C 1 := mul_le_mul_of_nonneg_right h4 hM.le
  · calc affineHeightImpl (S.eNNRealIdentity^[n i] x) ≤ C' * (S.d : ℝ) ^ n i := h5
      _ = C' / c * (c * (S.d : ℝ) ^ n i) := by field_simp
      _ ≤ max (C' / c) 0 * σ.J i := by
        apply mul_le_mul (le_max_left _ _) h1 (mul_pos hc hp).le (le_max_right _ _)
theorem gamDistinct (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {x} (hx : S.OverValuationCondition_2 x) (hn : 1 < S.n) (n : σ.I → ℕ) (h : σ.SubringMapsCondition S.d n) :
    σ.gam (σ.fixedFieldMemIcc S x n) ≠ 0 ∧ σ.gam (σ.fixedFieldMemIcc S x n) ≠ ⊤ ∧
      ∀ u : ℕ, (S.d : ℝ≥0∞) ^ u * σ.gam (σ.fixedFieldMemIcc S x fun i => n i - u) = σ.gam (σ.fixedFieldMemIcc S x n) := by
  obtain ⟨a, b, ha, hb, hab⟩ := σ.affineHeightPos S hx hn n h
  rw [σ.gamEqAffineHeight]
  refine ⟨?_, ?_, fun u => ?_⟩
  · intro h0
    have := σ.eNNRealBound_3 (f := σ.J) (g := fun i => affineHeightImpl (S.eNNRealIdentity^[n i] x)) (C := 0) ha.le zero_le_one
      (hab.mono fun i hi => by simpa using hi.1)
    rw [h0, σ.oneIdentity_32, mul_zero, mul_one] at this
    exact (ENNReal.ofReal_pos.2 ha).ne' (nonpos_iff_eq_zero.1 this)
  · have := σ.eNNRealBound_3 (f := fun i => affineHeightImpl (S.eNNRealIdentity^[n i] x)) (g := σ.J) (C := 0) zero_le_one hb
      (hab.mono fun i hi => by simpa using hi.2)
    rw [σ.oneIdentity_32, mul_one, ENNReal.ofReal_one, one_mul] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  · rw [σ.gamEqAffineHeight]
    obtain ⟨B, hB⟩ := existsSubring_26 S u
    have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
    have hon : ∀ m : ℕ, S.subringInProof_3 (S.eNNRealIdentity^[m] x) := by
      intro m
      induction m with
      | zero => exact hx.1
      | succ m hm => rw [Function.iterate_succ_apply']; exact TwoLeIdealMvPolynomialTrdegData.subringInProof_3.eNNRealIdentity hm
    have logHeightLeFinrank : ∀ᶠ i in σ.U, |affineHeightImpl (S.eNNRealIdentity^[n i] x) - (S.d : ℝ) ^ u * affineHeightImpl (S.eNNRealIdentity^[n i - u] x)| ≤ B :=
      (SubringMapsCondition.intermediateFieldGt h hd u).1.mono fun i hi => by
        have := hB _ (hon (n i - u))
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hi] at this
    have hdu : (0 : ℝ) ≤ (S.d : ℝ) ^ u := pow_nonneg (Nat.cast_nonneg _) _
    have e : ENNReal.ofReal ((S.d : ℝ) ^ u) = (S.d : ℝ≥0∞) ^ u := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h1 := σ.eNNRealBound_3 (f := fun i => affineHeightImpl (S.eNNRealIdentity^[n i] x)) (g := fun i => affineHeightImpl (S.eNNRealIdentity^[n i - u] x))
      (C := B) zero_le_one hdu (logHeightLeFinrank.mono fun i hi => by linarith [(abs_le.1 hi).2])
    have h2 := σ.eNNRealBound_3 (f := fun i => affineHeightImpl (S.eNNRealIdentity^[n i - u] x)) (g := fun i => affineHeightImpl (S.eNNRealIdentity^[n i] x))
      (C := B) hdu zero_le_one (logHeightLeFinrank.mono fun i hi => by linarith [(abs_le.1 hi).1])
    rw [ENNReal.ofReal_one, one_mul, e] at h1 h2
    exact le_antisymm h2 h1
theorem finrankLeMinpoly_5 (y : ι → AlgebraicClosureCarrier) :
    Module.finrank ℚ (modularFormCard.gen y).F ≤ ∏ j, (minpoly ℚ (y j)).natDegree := by
  classical
  have key : ∀ s : Finset ι, Module.finrank ℚ (IntermediateField.adjoin ℚ (y '' s)) ≤
      ∏ j ∈ s, (minpoly ℚ (y j)).natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      exact le_of_eq Finset.prod_empty.symm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
        IntermediateField.adjoin_union]
      refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (y a)).isIntegral
  have hu := key Finset.univ
  rw [Finset.coe_univ, Set.image_univ] at hu
  exact hu

theorem sumEqZero_32 (f : ι → σ.I → ℝ) (hf : ∀ j, σ.mvPolynomialIffHyperfilter (f j) = 0) :
    (σ.mvPolynomialIffHyperfilter fun i => ∑ j, f j i) = 0 := by
  classical
  have key : ∀ s : Finset ι, (σ.mvPolynomialIffHyperfilter fun i => ∑ j ∈ s, f j i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [σ.limsupENNRealIdentity] using σ.limsupENNRealEqZero (c := 0) ENNReal.zero_ne_top
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_antisymm ((σ.addBound_164 _ _).trans (by rw [hf a, ih, zero_add])) (by simp)
  exact key Finset.univ

theorem gamBound_3 {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0)
    (h : ∀ j, ∃ k, a j = b k) : σ.gam a ≤ σ.gam b := by
  have key := σ.multiplicativeIff a b ha 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    unfold valueGroupInProof
    refine Finset.sup_le fun j _ => ?_
    obtain ⟨k, hk⟩ := h j
    rw [hk]
    exact Finset.le_sup (f := fun k => O.valuation (b k)) (Finset.mem_univ k)
  simpa using key

theorem gamNeTop (x : ι → σ.Q) (h : ∀ j, σ.gam ![1, x j] ≠ ⊤) :
    σ.gam (fun o : Option ι => o.elim 1 x) ≠ ⊤ := by
  classical
  have key : ∀ s : Finset ι,
      σ.gam (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun o : Option ι => o.elim 1 fun j => if j ∈ (∅ : Finset ι) then x j else 1) = fun _ => 1 := by
        funext o
        cases o <;> simp
      rw [h1, σ.gamEqZero]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have hz : (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ 0 := fun h0 => by
        simpa using congrFun h0 none
      have hvImpl : (![1, x a] : Fin 2 → σ.Q) ≠ 0 := fun h0 => by
        simpa using congrFun h0 0
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h a⟩) ?_
      rw [← σ.gamIdentity_6 hz hvImpl]
      refine σ.gamBound_3 (fun h0 => by simpa using congrFun h0 none) ?_
      rintro (_ | j)
      · exact ⟨(none, 0), by simp⟩
      · by_cases hj : j = a
        · subst hj
          exact ⟨(none, 1), by simp⟩
        · by_cases hs : j ∈ s
          · exact ⟨(some j, 0), by simp [hj, hs]⟩
          · exact ⟨(none, 0), by simp [hj, hs]⟩
  simpa using key Finset.univ

theorem finrankEqLog_2 (x : ι → σ.Q) (h : ∀ j, σ.MatrixDerivationCondition (x j)) : (∃ d, ∀ᶠ i in σ.U,
    Module.finrank ℚ (modularFormCard.gen fun j => σ.rep (x j) i).F = d) ∧ (σ.mvPolynomialIffHyperfilter fun i => ∑ j, subfieldToReal (σ.rep (x j) i)) = 0 ∧
    (σ.mvPolynomialIffHyperfilter fun i => Real.log |(NumberField.discr (modularFormCard.gen fun j => σ.rep (x j) i).F : ℝ)|) = 0 ∧ σ.gam x ≠ ⊤ := by
  have isDedekindDomainHeightOneSpectrum_8 : (σ.mvPolynomialIffHyperfilter fun i => ∑ j, subfieldToReal (σ.rep (x j) i)) = 0 :=
    σ.sumEqZero_32 (fun j i => subfieldToReal (σ.rep (x j) i)) fun j => (h j).2.1
  obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ i in σ.U, Module.finrank ℚ (modularFormCard.gen fun j => σ.rep (x j) i).F = d := by
    choose D hD using fun j => (h j).1
    have hB : ∀ᶠ i in σ.U, ∃ a : Fin (∏ j, D j + 1),
        Module.finrank ℚ (modularFormCard.gen fun j => σ.rep (x j) i).F = a := by
      filter_upwards [Filter.eventually_all.2 hD] with i hi
      refine ⟨⟨_, Nat.lt_succ_of_le ((finrankLeMinpoly_5 _).trans ?_)⟩, rfl⟩
      exact Finset.prod_le_prod fun j _ => hi j
    obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 hB
    exact ⟨a, ha⟩
  refine ⟨⟨d, hd⟩, isDedekindDomainHeightOneSpectrum_8, ?_, ?_⟩
  · have key := σ.eNNRealBound_3 (f := fun i => Real.log |(NumberField.discr (modularFormCard.gen fun j => σ.rep (x j) i).F : ℝ)|)
      (g := fun i => ∑ j, subfieldToReal (σ.rep (x j) i)) (p := 1) (q := (d : ℝ) ^ 3) (C := 0) zero_le_one
      (by positivity) (by
        filter_upwards [hd] with i hi
        have hle := logLeFinrank_3 fun j => σ.rep (x j) i
        rw [hi] at hle
        linarith)
    rw [isDedekindDomainHeightOneSpectrum_8, mul_zero, ENNReal.ofReal_one, one_mul] at key
    exact le_antisymm key (by simp)
  · by_cases hx : x = 0
    · rw [hx, show (0 : ι → σ.Q) = fun _ => 0 from rfl, σ.gamEqZero]
      exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top (σ.gamNeTop x fun j => (h j).2.2)
        (σ.gamBound_3 hx fun j => ⟨some j, rfl⟩)
theorem minpolyBound_6 {x y z : AlgebraicClosureCarrier} (hz : z ∈ ℚ⟮x⟯ ⊔ ℚ⟮y⟯) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz⟩ : ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) := minpoly.natDegree_le _
    _ ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ := finrank_sup_le _ _
    _ = _ := by rw [adjoin.finrank hx, adjoin.finrank hy]

theorem maxLeS {M : Type} [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]
    {x y s : M} (h1 : 1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hxy : x * y ≤ s) : max 1 x * max 1 y ≤ s := by
  rcases le_total 1 x with h | h <;> rcases le_total 1 y with h' | h'
  · rwa [max_eq_right h, max_eq_right h']
  · rwa [max_eq_right h, max_eq_left h', mul_one]
  · rwa [max_eq_left h, max_eq_right h', one_mul]
  · rwa [max_eq_left h, max_eq_left h', one_mul]

theorem gamBound_4 {a b c g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O →
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) :
    σ.gam ![1, c] ≤ σ.gam ![1, a] + σ.gam ![1, b] := by
  have hNeInProof : ∀ t : σ.Q, (![1, t] : Fin 2 → σ.Q) ≠ 0 := fun t ht => by
    simpa using congr_fun ht 0
  rw [← σ.gamIdentity_6 (hNeInProof a) (hNeInProof b)]
  have key := σ.multiplicativeIff ![1, c] (fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2) (hNeInProof c) 1 1 hg
    (fun O hO => by
      have hvImpl : ∀ t : σ.Q, valueGroupInProof O ![1, t] = max 1 (O.valuation t) := fun t => by
        simp [valueGroupInProof, Fin.univ_succ]
      have hle : ∀ p : Fin 2 × Fin 2, O.valuation (![1, a] p.1 * ![1, b] p.2) ≤
          valueGroupInProof O fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2 := fun p =>
        Finset.le_sup (f := fun p : Fin 2 × Fin 2 => O.valuation (![1, a] p.1 * ![1, b] p.2))
          (Finset.mem_univ p)
      rw [pow_one, pow_one, hvImpl]
      refine (h O hO).trans (maxLeS ?_ ?_ ?_ ?_)
      · simpa using hle (0, 0)
      · simpa using hle (1, 0)
      · simpa using hle (0, 1)
      · simpa using hle (1, 1))
  simpa using key

theorem algebraMapInProof_34 (c : AlgebraicClosureCarrier) : σ.MatrixDerivationCondition (algebraMap AlgebraicClosureCarrier σ.Q c) := by
  have hrep : ∀ᶠ i in σ.U, σ.rep (algebraMap AlgebraicClosureCarrier σ.Q c) i = c :=
    (σ.repIdentity_9 0 0 c 0).mono fun i h => h.2.2.2.2.1
  refine ⟨⟨(minpoly ℚ c).natDegree, hrep.mono fun i hi => by rw [hi]⟩, ?_, ?_⟩
  · have hle := σ.eNNRealBound_3 (f := fun i => subfieldToReal (σ.rep (algebraMap AlgebraicClosureCarrier σ.Q c) i)) (g := fun _ => 0)
      (p := 1) (q := 1) (C := subfieldToReal c) zero_le_one zero_le_one (hrep.mono fun i hi => by simp [hi])
    have h0 : σ.mvPolynomialIffHyperfilter (fun _ => (0 : ℝ)) = 0 := by
      rw [limsupENNRealIdentity]; exact σ.limsupENNRealEqZero ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_one, one_mul, h0] at hle
    exact le_antisymm hle zero_le
  · have key := σ.multiplicativeIff ![1, algebraMap AlgebraicClosureCarrier σ.Q c] (fun _ : Fin 1 => (1 : σ.Q))
      (fun h => by simpa using congr_fun h 0) 1 1 one_ne_zero (fun O hO => by
        have hc : O.valuation (algebraMap AlgebraicClosureCarrier σ.Q c) ≤ 1 := O.valuation_le_one ⟨_, hO c⟩
        simp [valueGroupInProof, Fin.univ_succ, hc])
    rw [σ.gamEqZero] at key
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top (by simpa using key)

theorem hDDepGt {a b c : σ.Q} (ha : σ.MatrixDerivationCondition a) (hb : σ.MatrixDerivationCondition b)
    (hc : ∀ᶠ i in σ.U, ∀ E : Subfield AlgebraicClosureCarrier, σ.rep a i ∈ E → σ.rep b i ∈ E → σ.rep c i ∈ E)
    (hg : σ.gam ![1, c] ≤ σ.gam ![1, a] + σ.gam ![1, b]) : σ.MatrixDerivationCondition c := by
  obtain ⟨⟨D, hD⟩, hra, hga⟩ := ha
  obtain ⟨⟨D', hD'⟩, depGt_2, hgb⟩ := hb
  refine ⟨⟨D * D', ?_⟩, ?_, ?_⟩
  · filter_upwards [hc, hD, hD'] with i hi h1 h2
    refine (minpolyBound_6 ?_).trans (Nat.mul_le_mul h1 h2)
    exact hi (ℚ⟮σ.rep a i⟯ ⊔ ℚ⟮σ.rep b i⟯).toSubfield
      ((le_sup_left : ℚ⟮σ.rep a i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
      ((le_sup_right : ℚ⟮σ.rep b i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
  · have hle := σ.eNNRealBound_3 (f := fun i => subfieldToReal (σ.rep c i)) (g := fun i => subfieldToReal (σ.rep a i) + subfieldToReal (σ.rep b i))
      (p := 1) (q := 1) (C := 0) zero_le_one zero_le_one (hc.mono fun i hi => by
        have := sumBound_115 ![σ.rep a i, σ.rep b i] (a := σ.rep c i) fun E hE => hi E (hE 0) (hE 1)
        simpa [Fin.sum_univ_two] using this)
    simp only [ENNReal.ofReal_one, one_mul] at hle
    have := hle.trans (σ.addBound_164 _ _)
    unfold hasDerivAtEqEta at hra depGt_2 ⊢
    rw [hra, depGt_2, add_zero] at this
    exact le_antisymm this zero_le
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hga, hgb⟩) hg

theorem algebraicClosureLePow : ∃ E : IntermediateField AlgebraicClosureCarrier σ.Q, ∀ a, a ∈ E ↔ σ.MatrixDerivationCondition a := by
  refine ⟨{ carrier := {a | σ.MatrixDerivationCondition a}
            mul_mem' := fun {a b} ha hb => σ.hDDepGt ha hb
              ((σ.repIdentity_9 a b 0 0).mono fun i hi E h1 h2 => by rw [hi.2.1]; exact mul_mem h1 h2)
              (σ.gamBound_4 one_ne_zero fun O _ => by
                rw [map_one, one_mul, O.valuation.map_mul]
                exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))
            one_mem' := by simpa using σ.algebraMapInProof_34 1
            add_mem' := fun {a b} ha hb => σ.hDDepGt ha hb
              ((σ.repIdentity_9 a b 0 0).mono fun i hi E h1 h2 => by rw [hi.1]; exact add_mem h1 h2)
              (σ.gamBound_4 one_ne_zero fun O _ => by
                rw [map_one, one_mul]
                refine max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  ((O.valuation.map_add a b).trans (max_le ?_ ?_))
                · exact le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)
                · exact le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))
            zero_mem' := by simpa using σ.algebraMapInProof_34 0
            algebraMap_mem' := σ.algebraMapInProof_34
            inv_mem' := fun a ha => by
              by_cases h0 : a = 0
              · simpa [h0] using σ.algebraMapInProof_34 0
              refine σ.hDDepGt (b := a) ha ha
                ((σ.repIdentity_9 a a 0 0).mono fun i hi E h1 _ => by rw [hi.2.2.1]; exact inv_mem h1)
                (σ.gamBound_4 h0 fun O _ => ?_)
              have hvImpl : O.valuation a ≠ 0 := by simpa using h0
              rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ hvImpl, max_comm]
              exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _) }, fun _ => Iff.rfl⟩
theorem natDegreeBound_37 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {χ : Polynomial Ω}
    (hm : χ.Monic) {a : Ω} (h : χ.eval a = 0) :
    valueGroupInProof O ![1, a] ≤ valueGroupInProof O fun k : Fin (χ.natDegree + 1) => χ.coeff k := by
  set M := valueGroupInProof O fun k : Fin (χ.natDegree + 1) => χ.coeff k
  have hc : ∀ k, k ≤ χ.natDegree → O.valuation (χ.coeff k) ≤ M := fun k hk =>
    Finset.le_sup (f := fun k : Fin (χ.natDegree + 1) => O.valuation (χ.coeff k)) (Finset.mem_univ ⟨k, by omega⟩)
  have h1 : 1 ≤ M := by simpa [hm.coeff_natDegree] using hc _ le_rfl
  have ha : O.valuation a ≤ M := by
    by_contra hlt
    push Not at hlt
    have ha0 : O.valuation a ≠ 0 := (lt_of_lt_of_le zero_lt_one (h1.trans hlt.le)).ne'
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at h
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hlead : χ.coeff (n + 1) = 1 := hn' ▸ hm.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, hn', Finset.sum_range_succ, hlead, one_mul, add_eq_zero_iff_eq_neg] at h
    have hlt' : O.valuation (∑ i ∈ Finset.range (n + 1), χ.coeff i * a ^ i) < O.valuation (a ^ (n + 1)) := by
      refine Valuation.map_sum_lt _ (by simpa using ha0) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, map_pow, pow_succ]
      calc O.valuation (χ.coeff i) * O.valuation a ^ i ≤ M * O.valuation a ^ n :=
            mul_le_mul' (hc i (by omega)) (pow_le_pow_right₀ (h1.trans hlt.le) (by omega))
        _ < O.valuation a ^ n * O.valuation a := by
            rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt (pow_pos (zero_lt_iff.2 ha0) n)
    rw [h, Valuation.map_neg] at hlt'
    exact lt_irrefl _ hlt'
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · simpa using h1
  · simpa using ha

theorem minpolyLeNatDegree_2 (F : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ F]
    {p : Polynomial AlgebraicClosureCarrier} (hp : p ≠ 0) (hc : ∀ k, p.coeff k ∈ F) {x : AlgebraicClosureCarrier} (hx : p.eval x = 0) :
    (minpoly ℚ x).natDegree ≤ p.natDegree * Module.finrank ℚ F := by
  obtain ⟨q, hq⟩ : p ∈ Polynomial.lifts (algebraMap F AlgebraicClosureCarrier) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩
  replace hq : q.map (algebraMap F AlgebraicClosureCarrier) = p := hq
  have hq0Impl : q ≠ 0 := by rintro rfl; exact hp (by simpa using hq.symm)
  have evalDerivative_2 : Polynomial.aeval x q = 0 := by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hx]
  have hint : IsIntegral F x := IsAlgebraic.isIntegral ⟨q, hq0Impl, evalDerivative_2⟩
  have hdegImpl : (minpoly F x).natDegree ≤ p.natDegree := by
    rw [← hq, Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F x evalDerivative_2) hq0Impl
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮x⟯ := FiniteDimensional.trans ℚ F F⟮x⟯
  have h1 := minpoly.natDegree_le (A := ℚ) (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  rw [← Module.finrank_mul_finrank ℚ F F⟮x⟯, IntermediateField.adjoin.finrank hint] at h1
  have h2 : minpoly ℚ x = minpoly ℚ (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) := by
    convert (minpoly.algebraMap_eq (A := ℚ) (algebraMap F⟮x⟯ AlgebraicClosureCarrier).injective
      ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩) using 2
    rfl
  rw [h2]
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hdegImpl

theorem adjoinIntermediateField (s : Set σ.Q) (hs : ∀ b ∈ s, σ.MatrixDerivationCondition b) {a : σ.Q} (ha : IsAlgebraic (adjoin AlgebraicClosureCarrier s) a)
    (h : σ.hasDerivAtEqEta a = 0) : σ.MatrixDerivationCondition a := by
  obtain ⟨E, hE⟩ := σ.algebraicClosureLePow
  have insertInProof_7 : adjoin AlgebraicClosureCarrier s ≤ E := IntermediateField.adjoin_le_iff.2 fun b hb => (hE b).2 (hs b hb)
  set χ : Polynomial σ.Q := (minpoly (adjoin AlgebraicClosureCarrier s) a).map (algebraMap (adjoin AlgebraicClosureCarrier s) σ.Q) with hχ
  have hm : χ.Monic := (minpoly.monic ha.isIntegral).map _
  have oneLeExpExp : χ.eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have hcoefImpl : ∀ n, χ.coeff n ∈ adjoin AlgebraicClosureCarrier s := fun n => by
    rw [hχ, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  have finsuppSingle_53 : ∀ k : Fin (χ.natDegree + 1), σ.MatrixDerivationCondition (χ.coeff k) := fun k => (hE _).1 (insertInProof_7 (hcoefImpl k))
  obtain ⟨⟨d, hd⟩, -, -, hfin⟩ := σ.finrankEqLog_2 (fun k : Fin (χ.natDegree + 1) => χ.coeff k) finsuppSingle_53
  refine ⟨⟨χ.natDegree * d, ?_⟩, h, ?_⟩
  · obtain ⟨P, hP, hPe⟩ := σ.polynomialEqEval_10 χ
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at oneLeExpExp
    filter_upwards [hP, hd, hPe a, σ.repIdentity_9 0 0 0 0] with i hPi hdi heiImpl h0
    have hNeInProof : P i ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have := (modularFormCard.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).fin
    refine (minpolyLeNatDegree_2
      (modularFormCard.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).F hNeInProof (fun k => ?_) ?_).trans
      (by rw [hPi.1, hdi])
    · rcases hPi.2 k with ⟨hk, -⟩ | ⟨hk, hk'⟩
      · rw [hk]
        exact zero_mem _
      · rw [hk']
        have := Polynomial.le_natDegree_of_mem_supp k hk
        exact modularFormCard.genMembership (fun j : Fin (χ.natDegree + 1) => σ.rep (χ.coeff j) i) ⟨k, by omega⟩
    · rw [← heiImpl.1, oneLeExpExp]
      exact h0.2.2.2.2.2.2 rfl
  · have := σ.multiplicativeIff ![1, a] (fun k : Fin (χ.natDegree + 1) => χ.coeff k) (by simp) 1 1 one_ne_zero
      fun O _ => by simpa using natDegreeBound_37 O hm oneLeExpExp
    simp only [Nat.cast_one, one_mul] at this
    exact ne_top_of_le_ne_top hfin this
theorem minpolyLeFinrank_3 {D : ℕ} (K : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ K]
    (c : ℕ → AlgebraicClosureCarrier) (hc : ∀ n ≤ D, c n ∈ K) (h0 : ∃ n ≤ D, c n ≠ 0) {x : AlgebraicClosureCarrier}
    (hx : ∑ n ∈ Finset.range (D + 1), c n * x ^ n = 0) :
    (minpoly ℚ x).natDegree ≤ D * Module.finrank ℚ K := by
  classical
  set c' : ℕ → K := fun n => if h : n ≤ D then ⟨c n, hc n h⟩ else 0 with hc'
  set q : Polynomial K := ∑ n ∈ Finset.range (D + 1), Polynomial.C (c' n) * Polynomial.X ^ n with hq
  have hcoeff : ∀ m, q.coeff m = if m ∈ Finset.range (D + 1) then c' m else 0 := by
    intro m
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  obtain ⟨n₀, hn₀, hRep_5⟩ := h0
  have hq0Impl : q ≠ 0 := by
    intro h
    have := hcoeff n₀
    rw [h, Polynomial.coeff_zero] at this
    have h' := congrArg (fun y : K => (y : AlgebraicClosureCarrier)) this
    exact hRep_5 (by simpa [hc', hn₀, Nat.lt_succ_of_le hn₀] using h'.symm)
  have evalDerivative_2 : Polynomial.aeval x q = 0 := by
    rw [← hx, hq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnDImpl : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    simp [hc', hnDImpl]
  have coeffCondition_101 : q.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hint : IsIntegral K x := (show IsAlgebraic K x from ⟨q, hq0Impl, evalDerivative_2⟩).isIntegral
  have hK : (minpoly K x).natDegree ≤ D := by
    have := minpoly.degree_le_of_ne_zero K x hq0Impl evalDerivative_2
    exact (Polynomial.natDegree_le_natDegree this).trans coeffCondition_101
  set L : IntermediateField ℚ AlgebraicClosureCarrier := (IntermediateField.adjoin K {x}).restrictScalars ℚ
  have hxL : x ∈ L := (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.mem_adjoin_simple_self K x)
  have hL : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K (IntermediateField.adjoin K {x}) :=
    (Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {x})).symm
  have hNeTopOfLeNeTopIdentity : FiniteDimensional ℚ L := by
    refine Module.finite_of_finrank_pos ?_
    rw [hL, IntermediateField.adjoin.finrank hint]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  have hminImpl := minpoly.natDegree_le (A := ℚ) (⟨x, hxL⟩ : L)
  rw [IntermediateField.minpoly_eq] at hminImpl
  calc (minpoly ℚ x).natDegree ≤ Module.finrank ℚ L := hminImpl
    _ = Module.finrank ℚ K * (minpoly K x).natDegree := by rw [hL, IntermediateField.adjoin.finrank hint]
    _ ≤ Module.finrank ℚ K * D := Nat.mul_le_mul_left _ hK
    _ = D * Module.finrank ℚ K := Nat.mul_comm _ _
theorem finrankInProof_20 {D : ℕ} (K : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ K] (χ : Polynomial σ.Q) (h0 : χ ≠ 0)
    (hc : ∀ n, ∀ᶠ i in σ.U, σ.rep (χ.coeff n) i ∈ K) (hD : χ.natDegree ≤ D) {a : σ.Q} (h : χ.eval a = 0) :
    σ.IntermediateFieldFiniteDimensional a (D * Module.finrank ℚ K) := by
  classical
  have hrep : ∀ b : σ.Q, ((σ.rep b : σ.I → AlgebraicClosureCarrier) : σ.Q) = b := fun b => Quotient.out_eq b
  have hK : ∀ᶠ i in σ.U, ∀ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i ∈ K :=
    (Filter.eventually_all_finset _).2 fun n _ => hc n
  have hlead : ∀ᶠ i in σ.U, σ.rep (χ.coeff χ.natDegree) i ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun hz => ?_
    apply Polynomial.leadingCoeff_ne_zero.2 h0
    rw [Polynomial.leadingCoeff, ← hrep (χ.coeff χ.natDegree)]
    exact Filter.Germ.coe_eq.2 hz
  have hsum : ((fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n :
      σ.I → AlgebraicClosureCarrier) : σ.Q) = ((0 : σ.I → AlgebraicClosureCarrier) : σ.Q) := by
    have e : (fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n) =
        ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n := by
      ext i
      simp [Finset.sum_apply]
    have h2 : ((∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → AlgebraicClosureCarrier) : σ.Q) =
        ∑ n ∈ Finset.range (D + 1), ((σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → AlgebraicClosureCarrier) : σ.Q) :=
      map_sum (Filter.Germ.coeRingHom (σ.U : Filter σ.I)) _ _
    rw [e, h2]
    simp only [Filter.Germ.coe_mul, Filter.Germ.coe_pow, hrep]
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), h]
    rfl
  filter_upwards [hK, hlead, Filter.Germ.coe_eq.1 hsum] with i hIndexEqSubgroup hli heiImpl
  refine minpolyLeFinrank_3 K (fun n => σ.rep (χ.coeff n) i)
    (fun n hn => hIndexEqSubgroup n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) ⟨_, hD, hli⟩ heiImpl

end UltrafilterTendstoAtTopRepData

end
end ValuationHeightToolkit
