module
public import P.VarietiesOverNumberFields.LocalHeightSums.ExistsIsMaxOrderIndexSet
public import P.VarietiesOverNumberFields.LocalHeightSums.NormLeBound
public import P.VarietiesOverNumberFields.LocalHeightSums.ExistsClosedsMvPolynomial
public import P.VarietiesOverNumberFields.LocalHeightSums.ExistsDim
public import P.VarietiesOverNumberFields.LocalHeightSums.PlaceBound
public import P.VarietiesOverNumberFields.LocalHeightSums.SumLeSubmoduleSubfield

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

private theorem algOfSize_6 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem nBound_45 {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem logBound_137 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem hDEqn {k : Type} [Field k] {V : Variety k} {D : V.Divisor} {U : V.X.affineOpens}
    {f : V.K} (hf : D.EqnCondition_3 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.supportIdentity_2) : IsUnitAt x f := by
  have hu : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.eqnNeZero x)] at h

private theorem placeGtLog (hL : NumberFieldPlaceCondition) {k : Type} [Field k] {V : Variety k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.Point F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt P.pt (f i))
    (c : Place F → Fin (q + 1)) : (fun w : Place F => -Real.log (w.norm (P.value (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.valueIff).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem ptsLeEval (hL : NumberFieldPlaceCondition) (isIntegralInProof_181 : NumberFieldEqnConditionCondition) (containsSpecialLinearLog : NumberFieldCondition_9) (finrankInProof_22 : NumberFieldDimCondition)
    (hRankEqDim : RankDimCondition) (formHeightImpl : NumberFieldCharZeroCondition) (finrankInProof_27 : NumberFieldAdjoinCondition) (finrankInProof_25 : NumberFieldAffineOpensCondition)
    (finrankInProof_26 : ClosedsSupportIdentityCondition) {G₀ : ℕ → ℕ} (finrankInProof_28 : NumberFieldPointCondition G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : NumberFieldDimCondition_4 e err) (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ)
    (D : Fin p → V.Divisor) (hK : K.IsHomogeneousEvalCondition) (hA : A.AtTopDimCondition) (hD : ∀ i, (D i).IsClosedPresheafCondition) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (logDiscr : Fin p → V.LocalHeight), K.IsWeilFunction hXIdentity_3 → A.IsWeilFunction submoduleSubfield_3 →
        (∀ i, (D i).IsWeilFunction (logDiscr i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.Point F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (Place F)) (j : T → Fin p),
            hXIdentity_3.height P + (∑ w : T, (logDiscr (j w) F P w - w.1.logNorm)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * submoduleSubfield_3.height P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := containsSpecialLinearLog k V A hA
  let elimInProof_173 : Option (Option (Fin p)) → V.Divisor := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, hNeInProof, heq⟩ := isIntegralInProof_181 k V (Option (Option (Fin p))) elimInProof_173
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := existsDim_2 hRankEqDim finrankInProof_22 formHeightImpl K hK 𝒜.τ 𝒜.independent
  choose sz heightLeFinrank using (finrankInProof_22 k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := nBound_45
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have modelCondition_11 : 𝒜.CardNatAbsCondition g := ⟨by omega, fun i j => algOfSize_6 (hgb (.inl (i, j))) (heightLeFinrank _)⟩
  have hasCompactSupportInProof_6 : AlgOfSize g 𝒜.τ φ := algOfSize_6 (by omega) (heightLeFinrank φ)
  have hfsImpl : ∀ o i, AlgOfSize g 𝒜.τ (f o i) := fun o i => algOfSize_6 (hgb (.inr (.inl (o, i)))) (heightLeFinrank _)
  have sizedInProof_31 : ∀ l, AlgOfSize g 𝒜.τ (σ l) := fun l => algOfSize_6 (hgb (.inr (.inr l))) (heightLeFinrank _)
  have hmgImpl : m ≤ g := by omega
  have hSingleEqBy : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, hZImpl, hZP⟩ := existsClosedsMvPolynomial finrankInProof_26 𝒜 hNeInProof (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) elimInProof_173
  refine ⟨Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr => ?_⟩
  let N : ℕ+ := factorial (G₀ g)
  obtain ⟨SubfieldAlgebraicIndependent_2, extInProof_15⟩ := normLeBound_2 hL finrankInProof_25 𝒜 K hXIdentity_3 (f none) hValueNonneg_38 (hf none) N
  obtain ⟨MulIdentityElimBoundCondition, hNoetherian⟩ := normLeBound_2 hL finrankInProof_25 𝒜 A submoduleSubfield_3 (f (some none)) hlAImpl (hf (some none)) N
  choose PolynomialEvalCondition transcendentalZMod using fun i => normLeBound_2 hL finrankInProof_25 𝒜 (D i) (logDiscr i) (f (some (some i))) (hOneLeLogDiscr i)
    (hf (some (some i))) N
  obtain ⟨N'', hNLeM⟩ := placeBound hL finrankInProof_27 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let GaussianRealDistCondition : ℕ+ := SubfieldAlgebraicIndependent_2 * MulIdentityElimBoundCondition * ∏ i, PolynomialEvalCondition i
  have hFinrankLeFactorial : SubfieldAlgebraicIndependent_2 ∣ GaussianRealDistCondition := dvd_mul_of_dvd_left (dvd_mul_right SubfieldAlgebraicIndependent_2 MulIdentityElimBoundCondition) _
  have hdA : MulIdentityElimBoundCondition ∣ GaussianRealDistCondition := dvd_mul_of_dvd_left (dvd_mul_left MulIdentityElimBoundCondition SubfieldAlgebraicIndependent_2) _
  have hDBound : ∀ i, PolynomialEvalCondition i ∣ GaussianRealDistCondition := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (GaussianRealDistCondition : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P hAddLeZ hE T j => ?_⟩
  obtain ⟨hallImpl, hunit, hsupp, hExceptionalIdentity⟩ := hZP F P hAddLeZ
  have hResolveLeftIdentity_2 := (finrankInProof_28 g k V q s 𝒜 modelCondition_11 F P hallImpl).resolve_left
    (hExceptionalIdentity _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => exists_isMaxOrderIndexSet 𝒜 P ⟨0, hallImpl 0⟩ w
  have hcoord : ∀ (w : Place F) j, w.norm (P.value (𝒜.t (c w) j)) ≤ w.bound N := fun w => hResolveLeftIdentity_2 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ modelCondition_11 hφ hasCompactSupportInProof_6
    (fun i => ⟨hf none i, hfsImpl none i⟩) hσ hmgImpl sizedInProof_31 (fun i => ⟨hf (some none) i, hfsImpl (some none) i⟩) F P hallImpl).resolve_left
    (hExceptionalIdentity _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), hfsImpl _ _⟩)
  obtain ⟨locInProof_64, hLogBound_42⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T), u w = logDiscr (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then logDiscr (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨submoduleInProof_51, hAlgebraMapEqAeval_2⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.value (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.value (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have hSLeMul_2 : ∑ w : T, (logDiscr (j w) F P w - w.1.logNorm) = ∑ w ∈ T, (locInProof_64 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hLogBound_42 w w.2]
  have hLogIdentity_54 : ∑ w : T, (-Real.log (w.1.norm (P.value (f (some (some (j w))) (c w)))) - w.1.logNorm) =
      ∑ w ∈ T, (submoduleInProof_51 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hAlgebraMapEqAeval_2 w w.2]
  have aevalPderiv_5 : ∀ w : Place F, |hXIdentity_3 F P w - -Real.log (w.norm (P.value (f none (c w))))| ≤ Real.log (w.bound GaussianRealDistCondition) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (extInProof_15 F P w (c w) (hc w).1 (hsupp none) (hcoord w)).trans (logBound_137 hL w hFinrankLeFactorial)
  have hAb : ∀ w : Place F, |submoduleSubfield_3 F P w - -Real.log (w.norm (P.value (f (some none) (c w))))| ≤
      Real.log (w.bound GaussianRealDistCondition) := fun w => by
    rw [sub_neg_eq_add]
    exact (hNoetherian F P w (c w) (hc w).1 (hsupp (some none)) (hcoord w)).trans (logBound_137 hL w hdA)
  have hDb : ∀ w ∈ T, locInProof_64 w ≤ submoduleInProof_51 w + Real.log (w.bound GaussianRealDistCondition) := fun w hw => by
    rw [hLogBound_42 w hw, hAlgebraMapEqAeval_2 w hw]
    have h₁ := (le_abs_self _).trans
      (transcendentalZMod (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (hcoord w))
    have h₂ := logBound_137 hL w (hDBound (j ⟨w, hw⟩))
    linarith
  have hfK := placeGtLog hL P (f none)
    (fun i => hDEqn (hf none i) (hallImpl i) (hsupp none)) c
  have hlowImpl := hNLeM F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) hcoord
  have hest := sumLeSubmoduleSubfield hL GaussianRealDistCondition N'' (fun w => hXIdentity_3 F P w) (fun w => submoduleSubfield_3 F P w)
    (fun w => -Real.log (w.norm (P.value (f none (c w)))))
    (fun w => -Real.log (w.norm (P.value (f (some none) (c w))))) locInProof_64 submoduleInProof_51 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 hSingleEqBy hfK hlowImpl.1 aevalPderiv_5 hAb hDb
    (by rw [← hLogIdentity_54]; exact hineq) hlowImpl.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hdegImpl : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [hSLeMul_2] at ⊢
  unfold LocalHeight.height
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [hdegImpl] at hest
  linarith [hest]

end Arithmetic.CompleteVarieties.ArithmeticCondition_9
