module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DepIndep
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.ExistsLift
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

namespace GConditionCondition_6

section Values
variable {K F : Type} [Field K] [Field F]

private lemma algebraMapInProof_2 (z : Arithmetic.V.PointImpl K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [Arithmetic.V.PointImpl.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valueEqZero_2 (z : Arithmetic.V.PointImpl K F) : z.val 0 = 0 := by
  simp only [Arithmetic.V.PointImpl.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma mvPolynomialIdentity_17 (z : Arithmetic.V.PointImpl K F) {x y : K} (hxy : x / y ∈ z.A) (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hz0Impl : z.val y ≠ 0) : z.val (x / y) = z.val x / z.val y := by
  rw [eq_div_iff hz0Impl, ← algebraMapInProof_2 z hxy hy, div_mul_cancel₀ x h0]

end Values

private lemma boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : MvPolynomial σ ℤ} (hq : Bounded g q) :
    Bounded g' q :=
  ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private lemma monoHp {g' : ℕ} (hΦ : Φ.GenCardCondition g c U T) (h : g ≤ g') : Φ.GenCardCondition g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => AlgebraMapCondition_3.algOfSize h (h6Impl j),
    fun l => ⟨AlgebraMapCondition_3.algOfSize h (h7 l).1, fun i => AlgebraMapCondition_3.algOfSize h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, e⟩ := h3 a b l
  exact ⟨q, boundedDegree h hq, e⟩

private lemma addLeG_4 (hΦ : Φ.GenCardCondition g c U T) : Φ.n + 1 ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra hNeInProof
    have h1 := ha i i
    have h2 := ha i j
    rw [if_pos rfl] at h1
    rw [← hij, h1, if_neg hNeInProof] at h2
    exact one_ne_zero h2
  have := Fintype.card_le_of_injective a hinj
  simp only [Fintype.card_fin] at this
  have := hΦ.2.1
  omega

private lemma cardBound_42 (hΦ : Φ.GenCardCondition g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have := hΦ.2.1
  have h1 := Finset.card_le_univ U
  have h2 := Finset.card_le_univ T
  simp only [Fintype.card_fin] at h2
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private lemma logBound_321 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (subringInProof_8 : F) (hf : subringInProof_8 ≠ 0) (d : ι₀ → F) (hP : ∀ i, d i ≠ 0 → P i) (N : ℝ)
    (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w subringInProof_8) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim subringInProof_8 d)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / subringInProof_8)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => subringInProof_8) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w subringInProof_8 := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim subringInProof_8 d)) := (Set.finite_range _).bddAbove
  have hSM : w subringInProof_8 ≤ ⨆ j : Option ι₀, w (j.elim subringInProof_8 d) := le_ciSup hbdd none
  obtain ⟨j₀, hMulLeAdd⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim subringInProof_8 d))
  cases j₀ with
  | none =>
    change w subringInProof_8 = _ at hMulLeAdd
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false,
      sub_zero, add_zero]
    rw [← hMulLeAdd]
    linarith
  | some i =>
    change w (d i) = _ at hMulLeAdd
    have hDPos : 0 < w (d i) := by rw [hMulLeAdd]; exact hS.trans_le hSM
    have hd0Impl : d i ≠ 0 := fun h => by rw [h, map_zero] at hDPos; exact lt_irrefl _ hDPos
    refine ⟨some ⟨i, hP i hd0Impl⟩, ?_⟩
    have hl : Real.log (w ((some ⟨i, hP i hd0Impl⟩ : Option {i // P i}).elim 1 fun β => d β.1 / subringInProof_8)) =
        Real.log (w (d i)) - Real.log (w subringInProof_8) := by
      rw [Option.elim_some, map_div₀, Real.log_div hDPos.ne' hS.ne']
    rw [hl, ← hMulLeAdd]
    split <;> linarith

open Classical in
private lemma arithmeticEqLog_5 {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    Arithmetic.V.infinitePlaceMult j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [Arithmetic.V.infinitePlaceMult]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra hwTImpl
  apply hw
  simp [hc w hwTImpl, hj, hu]

private lemma mulBoundInProof_487 {F : Type} [Field F] [NumberField F] (ω : LogForms ρ) {G G' : ℕ → ℕ}
    {g₁ : ℕ} (h₁ : 2 * (g + 1) ≤ g₁ + 1) (h₂ : 2 * G g₁ ≤ G' g)
    (h₃ : 2 * G (g₁ + finrank ℚ F) ≤ G' (g + finrank ℚ F)) (c : γ → F) (x : Fin (r + 1) → F) :
    2 * ω.logHeightFinrank_6 G g₁ c x ≤ ω.logHeightFinrank_6 G' g c x := by
  have hh : 0 ≤ logHeight x := logHeight_nonneg x
  have hA : 0 ≤ ω.heightOneSpectrumValuation_2 x + ∑ j, logHeight₁ (c j) :=
    add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hB : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have e₁ : 2 * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / ((g : ℝ) + 1) := by
    have h : (2 * ((g : ℝ) + 1)) ≤ (g₁ : ℝ) + 1 := by exact_mod_cast h₁
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e₂ : (2 * G g₁ : ℝ) ≤ G' g := by exact_mod_cast h₂
  have e₃ : (2 * G (g₁ + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h₃
  unfold LogForms.logHeightFinrank_6
  nlinarith [mul_le_mul_of_nonneg_right e₁ hh, mul_le_mul_of_nonneg_right e₂ hA, mul_le_mul_of_nonneg_right e₃ hB]

private lemma normLeEval {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (d : ℕ) :
    G^[4] g ≤ G' g ∧ 2 * (g + 1) ≤ G^[3] g + 1 ∧ 2 * G (G^[3] g) ≤ G' g ∧
      2 * G (G^[3] g + d) ≤ G' (g + d) := by
  have hG := hJImpl.1
  have hj : ∀ b, jump G b ≤ G' b := fun b => by simpa using hJImpl.2 b
  have lamTop : ∀ b n, n ≤ 6 → G^[n] b ≤ G' b := fun b n hn =>
    (hG.powLeJump_2 (le_trans (by linarith [hG.powBoundInProof_7 b])
      (hG.powLeSize (by norm_num : 2 ≤ 99) le_rfl))).trans (hj b)
  refine ⟨lamTop g 4 (by norm_num), ?_, ?_, ?_⟩
  · have h1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; exact hG.valuationStrictBound_2 g
    have h2 : g + 1 + (g + 1) ≤ G^[2] g := hG.add_memInProof h1 h1
    have h3 : G^[2] g ≤ G^[3] g := hG.powLeSize (by norm_num) le_rfl
    omega
  · show 2 * G^[4] g ≤ G' g
    have h2 : 2 ≤ G^[4] g := le_trans (by omega) (hG.addLeMax 4 g)
    exact (hG.mulLeMax h2 le_rfl : 2 * G^[4] g ≤ G^[5] g).trans (lamTop g 5 (by norm_num))
  · have ha : G^[3] g ≤ G^[3] (g + d) := hG.powLeSize le_rfl (Nat.le_add_right g d)
    have hb : d ≤ G^[3] (g + d) := le_trans (Nat.le_add_left d g) (hG.bLePow 3 _)
    have hd : G (G^[3] g + d) ≤ G^[5] (g + d) := hG.powBoundInProof_4 (hG.add_memInProof ha hb)
    have h2 : 2 ≤ G^[5] (g + d) := le_trans (by omega) (hG.addLeMax 5 _)
    exact (hG.mulLeMax h2 hd : 2 * G (G^[3] g + d) ≤ G^[6] (g + d)).trans (lamTop _ 6 (by norm_num))

end GConditionCondition_6

open GConditionCondition_6 in
theorem hderivLiftValuationCondition : GConditionCondition_6 := by
  classical
  intro G G' hJImpl hT hderivLift hCompInProof_16 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hb hValueNeZero_22 s hs hs0 hradImpl F _ _ z hz V hV
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨frameInProof_8, hB1, hB2, frameInProof_3⟩ := normLeEval (g := g) hJImpl (finrank ℚ F)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  set y := depInProof_14 c U ξ T
  let E : FieldCharZeroCharZeroQuotData := AlgebraMapCondition_3.depIndep hΦ
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := hT.1.1
  have ofSymmApply : SizeCalculus.DerivationFamCondition G := hT.1.2.2.2.2.2.2.2.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.powLeSize h le_rfl
  have hf2 : AlgOfSize (G^[2] g) y f := AlgebraMapCondition_3.algOfSizeAeval hT hG hΦ hValueNeZero_22 hs
  have h0 : AlgOfSize (G g) y 0 := by
    have h := (phiInProof_4 E g (ξ b) (ξ b) (hΦ.2.2.2.2.2.2 b).1 (hΦ.2.2.2.2.2.2 b).1).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have finInfLeD : ∀ i, E.FamImpl (G^[2] g) (fun j => ((Φ.D i).restrictScalars ℚ) (E.y j)) := fun i => by
    have hc := cardBound_42 hΦ
    have hg2 : g ≤ G^[2] g := hG.bLePow 2 g
    refine ⟨hc.trans hg2, hc.trans hg2, fun j => ?_⟩
    rcases j with j | t
    · change AlgOfSize _ y (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]
      exact AlgebraMapCondition_3.algOfSize (hle (i := 1) (by norm_num)) h0
    · exact AlgebraMapCondition_3.algOfSize hg2 ((hΦ.2.2.2.2.2.2 t).2 i)
  have hDf : ∀ i, AlgOfSize (G^[3] g) y (Φ.D i f) := fun i =>
    ofSymmApply E (G^[2] g) ((Φ.D i).restrictScalars ℚ) f (finInfLeD i) hf2
  have hfi : AlgOfSize (G^[3] g) y f⁻¹ := (phiInProof_4 E (G^[2] g) f f hf2 hf2).2.2.2.1
  have hq : ∀ i, AlgOfSize (G^[4] g) y (Φ.D i f / f) := fun i => by
    rw [div_eq_mul_inv]
    exact (phiInProof_4 E (G^[3] g) _ _ (hDf i) hfi).2.1
  have hdefImpl : ∀ {a}, AlgOfSize (G^[4] g) y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun ha =>
    hz _ (AlgebraMapCondition_3.algOfSize frameInProof_8 ha)
  have hfA : f ∈ z.A := (hdefImpl (AlgebraMapCondition_3.algOfSize (hle (by norm_num)) hf2)).1
  have hfz : z.val f ≠ 0 := (hdefImpl (AlgebraMapCondition_3.algOfSize (hle (by norm_num)) hf2)).2 hs0
  have hDistStrictBound : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := fun i =>
    mvPolynomialIdentity_17 z (hdefImpl (hq i)).1 hfA hs0 hfz
  obtain ⟨h, hh⟩ := CorollariesLogCotangentCondition_15.exists_liftImpl Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => CorollariesLogCotangentCondition_15.derivationMvPolynomial_4 (h i)
  have hδ : ∀ i p, aeval x (δ i p) = Φ.D i (aeval x p) := fun i p =>
    CorollariesLogCotangentCondition_15.aevalIdentity_112 (Φ.D i) (hh i) p
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), MvPolynomialAevalCondition_3 k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n :=
    fun L _ _ x' hx' h0 =>
      CorollariesLogCotangentCondition_15.trdegBound hρ Φ hb hValueNeZero_22 hh hs0 hradImpl L x' hx' (h0 none) fun i => h0 (some i)
  have hτ : ∀ j, aeval x (τ j) = j.elim f fun i => Φ.D i f := by
    intro j
    cases j with
    | none => rfl
    | some i => exact hδ i s
  have tendstoAtTop_25 : ∀ j, AlgOfSize (G^[3] g) y (aeval x (τ j)) := by
    intro j
    rw [hτ]
    cases j with
    | none => exact AlgebraMapCondition_3.algOfSize (hle (by norm_num)) hf2
    | some i => exact hDf i
  have castAddCard : Φ.GenCardCondition (G^[3] g) c U T := monoHp hΦ (hG.bLePow 3 g)
  have hz1Impl : TendstoHeightPushCondition (G (G^[3] g)) y z := fun a ha => hz a (AlgebraMapCondition_3.algOfSize frameInProof_8 ha)
  have hcard : Fintype.card (Option (Fin Φ.n)) ≤ G^[3] g := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (addLeG_4 hΦ).trans (hG.bLePow 3 g)
  have h₁ := hCompInProof_16 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T castAddCard b hb hValueNeZero_22 (Option (Fin Φ.n)) τ hcard tendstoAtTop_25 hcodim
    F z hz1Impl V hV
  have h₂ := hderivLift (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T castAddCard F z hz1Impl
  have key : ∀ w ∈ V, ∃ padicIntDistinct : Option {β : K × Fin Φ.n // AlgOfSize (G^[3] g) y β.1 ∧ Φ.D β.2 β.1 ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (padicIntDistinct.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))) -
            if ∃ _ : Unit, w (padicIntDistinct.elim 1 fun β => z.val β.1.1) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w _
    have hP : ∀ i, z.val (Φ.D i f) ≠ 0 → Φ.D i f ≠ 0 := fun i hi hD => hi (by rw [hD, valueEqZero_2])
    obtain ⟨c₀, hc₀⟩ := logBound_321 w (fun i => Φ.D i f ≠ 0) (z.val f) hfz (fun i => z.val (Φ.D i f)) hP
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c₀.map fun i => ⟨(f, i.1), AlgebraMapCondition_3.algOfSize (hle (by norm_num)) hf2, i.2⟩, ?_⟩
    have e₁ : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (Φ.D i f)) := by
      funext j
      rw [hτ]
      cases j <;> rfl
    rw [e₁]
    cases c₀ with
    | none => simpa using hc₀
    | some i => simpa [hDistStrictBound] using hc₀
  choose! padicIntDistinct algebraMapInProof_149 using key
  refine le_trans ?_ ((add_le_add h₁ (h₂ (fun _ => none) fun w => if w ∈ V then padicIntDistinct w else none)).trans ?_)
  · rw [arithmeticEqLog_5 _ _ rfl (fun _ => rfl) V _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [hw, ↓reduceIte]
    convert algebraMapInProof_149 w hw
  · have hE := mulBoundInProof_487 (g := g) ω hB1 hB2 frameInProof_3 (fun j => z.val (algebraMap k K (c j)))
      fun l => z.val (ξ l)
    linarith

end Corollaries.LogCotangent
