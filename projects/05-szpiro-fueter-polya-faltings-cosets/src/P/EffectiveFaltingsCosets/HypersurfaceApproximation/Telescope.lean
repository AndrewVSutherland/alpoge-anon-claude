module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DiscrHt
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.MonicEqZero
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.LogLeFinrank
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLePow

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CorollariesLogCotangentCondition_16
open NumberField Height Module MvPolynomial Arithmetic.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def finiteDimensionalLeDegree (Φ : ω.DerivDerivationVolumeMinorData o ξ) : List (Fin Φ.n) → K → List (Fin Φ.n × K)
  | [], _ => []
  | j :: w, g => (j, foldrToLinearMap Φ w g) :: finiteDimensionalLeDegree Φ w g

theorem nilConsEq_11 (Φ : ω.DerivDerivationVolumeMinorData o ξ) (w : List (Fin Φ.n)) (g : K) :
    (finiteDimensionalLeDegree Φ w g).length = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [finiteDimensionalLeDegree, ih]

theorem yMembership_31 {F : Type} [Field F] (z : PointImpl K F) {y : K} (h : z.val y ≠ 0) : y ∈ z.A := by
  by_contra hy
  exact h (by simp [PointImpl.val, hy])

theorem telescope (Φ : ω.DerivDerivationVolumeMinorData o ξ) {F : Type} [Field F] (z : PointImpl K F) (v : AbsoluteValue F ℝ)
    (w : List (Fin Φ.n)) (g : K)
    (hA : ∀ p ∈ finiteDimensionalLeDegree Φ w g, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    (h0 : z.val (foldrToLinearMap Φ w g) ≠ 0) :
    (∀ p ∈ finiteDimensionalLeDegree Φ w g, Φ.D p.1 p.2 ≠ 0) ∧ z.val g ≠ 0 ∧
      -Real.log (v (z.val g)) = ((finiteDimensionalLeDegree Φ w g).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum -
        Real.log (v (z.val (foldrToLinearMap Φ w g))) := by
  induction w with
  | nil => exact ⟨by simp [finiteDimensionalLeDegree], h0, by simp [finiteDimensionalLeDegree]⟩
  | cons j w ih =>
    have hu := hA (j, foldrToLinearMap Φ w g) List.mem_cons_self
    have hValuationEqOne : z.val (Φ.D j (foldrToLinearMap Φ w g)) ≠ 0 := h0
    have hCastNeZeroDistinct_3 : Φ.D j (foldrToLinearMap Φ w g) ≠ 0 := fun h => hValuationEqOne (by rw [h, z.valueEqZero_2])
    have hu0 : foldrToLinearMap Φ w g ≠ 0 := fun h => hCastNeZeroDistinct_3 (by rw [h, map_zero])
    have hmul : z.val (Φ.D j (foldrToLinearMap Φ w g) / foldrToLinearMap Φ w g) * z.val (foldrToLinearMap Φ w g) =
        z.val (Φ.D j (foldrToLinearMap Φ w g)) := by
      rw [← z.algebraMapInProof_2 hu.2.1 hu.1, div_mul_cancel₀ _ hu0]
    have hzu : z.val (foldrToLinearMap Φ w g) ≠ 0 := fun h => hValuationEqOne (by rw [← hmul, h, mul_zero])
    have hq : z.val (Φ.D j (foldrToLinearMap Φ w g) / foldrToLinearMap Φ w g) ≠ 0 := fun h => hValuationEqOne (by rw [← hmul, h, zero_mul])
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) hzu
    refine ⟨fun p hp => ?_, ih2, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hCastNeZeroDistinct_3
      · exact ih1 p hp
    · rw [show finiteDimensionalLeDegree Φ (j :: w) g = (j, foldrToLinearMap Φ w g) :: finiteDimensionalLeDegree Φ w g from rfl, List.map_cons, List.sum_cons, ih3,
        foldrEq_2, ← hmul, map_mul, Real.log_mul (v.pos hq).ne' (v.pos hzu).ne']
      ring

theorem subtypeEqL {α : Type} {p : α → Prop} (l : List α) (h : ∀ a ∈ l, p a) :
    ∃ L : List {a // p a}, L.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: L, by simp [hL]⟩

theorem rangeEqSum_4 {α : Type} (L : List α) (f : α → ℝ) {N : ℕ} (hN : L.length ≤ N) :
    ∑ s ∈ Finset.range N, ((L[s]?).map f).getD 0 = (L.map f).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih (by simpa using hN)]
    ring

theorem aevalEqAlgebraMap_3 {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : K)
    (x : Fin (r + 1) → K) : aeval (fun l => c * x l) p = c ^ e * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdegImpl := hp (mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdegImpl
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem aevalEqPow_9 {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} {i : ι'}
    (hσ : (σ i).IsHomogeneous e) {b : Fin (r + 1)} (hb : ξ b ≠ 0) :
    aeval ξ (σ i) = irredInProof_2 ξ σ b i * ξ b ^ e := by
  have h : ξ = fun l => ξ b * (ξ l / ξ b) := funext fun l => by field_simp
  rw [irredInProof_2, mul_comm]
  conv_lhs => rw [h]
  exact aevalEqAlgebraMap_3 hσ _ _

theorem logBound_659 (Φ : ω.DerivDerivationVolumeMinorData o ξ) {ι' : Type} [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) {F : Type} [Field F] (z : PointImpl K F) (v : AbsoluteValue F ℝ)
    (b : Fin (r + 1)) (hb : ∀ l, v (z.val (ξ l)) ≤ v (z.val (ξ b))) (hb0Impl : z.val (ξ b) ≠ 0)
    (y : ι' × List (Fin Φ.n)) (hcf : irredInProof_2 ξ σ b y.1 ∈ z.A)
    (hA : ∀ p ∈ finiteDimensionalLeDegree Φ y.2 (irredInProof_2 ξ σ b y.1), p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    {κ : ℝ} (hy : 1 ≤ κ * v (z.val (foldrToLinearMap Φ y.2 (irredInProof_2 ξ σ b y.1)))) :
    Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ((finiteDimensionalLeDegree Φ y.2 (irredInProof_2 ξ σ b y.1)).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum +
        Real.log κ := by
  have hMem_21 : ξ b ∈ z.A := yMembership_31 z hb0Impl
  have hValueNeZero_22 : ξ b ≠ 0 := fun h => hb0Impl (by rw [h, z.valueEqZero_2])
  have hw0 : z.val (foldrToLinearMap Φ y.2 (irredInProof_2 ξ σ b y.1)) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hy
    linarith
  obtain ⟨-, hg0, hSeqEqRange⟩ := telescope Φ z v y.2 _ hA hw0
  have hPosIffNeZeroIdentity := v.pos hw0
  have hκ : 0 < κ := by
    by_contra h
    push_neg at h
    nlinarith
  have hLogEqBy_18 : -Real.log (v (z.val (foldrToLinearMap Φ y.2 (irredInProof_2 ξ σ b y.1)))) ≤ Real.log κ := by
    have := Real.log_le_log (by norm_num) hy
    rw [Real.log_one, Real.log_mul hκ.ne' hPosIffNeZeroIdentity.ne'] at this
    linarith
  have hXPos : 0 < v (z.val (ξ b)) := v.pos hb0Impl
  have hsup : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun l => v (z.val (ξ l))) (Set.finite_range _).bddAbove b)
  have hkeyImpl : z.val (aeval ξ (σ y.1)) = z.val (irredInProof_2 ξ σ b y.1) * z.val (ξ b) ^ e := by
    rw [aevalEqPow_9 σ (hσ y.1) hValueNeZero_22, z.algebraMapInProof_2 hcf (pow_mem hMem_21 e), z.valuationEqUnder hMem_21]
  have hPosIdentity_14 : 0 < v (z.val (irredInProof_2 ξ σ b y.1)) := v.pos hg0
  have hExpIdentity_7 : 0 < v (z.val (irredInProof_2 ξ σ b y.1)) * v (z.val (ξ b)) ^ e := mul_pos hPosIdentity_14 (pow_pos hXPos e)
  have hle : v (z.val (irredInProof_2 ξ σ b y.1)) * v (z.val (ξ b)) ^ e ≤ ⨆ i, v (z.val (aeval ξ (σ i))) := by
    rw [← map_pow, ← map_mul, ← hkeyImpl]
    exact le_ciSup (f := fun i => v (z.val (aeval ξ (σ i)))) (Set.finite_range _).bddAbove y.1
  have hc0 := hPosIdentity_14.ne'
  have hClosedBallMembership := (pow_pos hXPos e).ne'
  rw [hsup]
  calc Real.log (v (z.val (ξ b)) ^ e / ⨆ i, v (z.val (aeval ξ (σ i))))
      ≤ Real.log (v (z.val (ξ b)) ^ e / (v (z.val (irredInProof_2 ξ σ b y.1)) * v (z.val (ξ b)) ^ e)) :=
        Real.log_le_log (div_pos (pow_pos hXPos e) (lt_of_lt_of_le hExpIdentity_7 hle))
          (div_le_div_of_nonneg_left (pow_pos hXPos e).le hExpIdentity_7 hle)
    _ = -Real.log (v (z.val (irredInProof_2 ξ σ b y.1))) := by
        rw [show v (z.val (ξ b)) ^ e / (v (z.val (irredInProof_2 ξ σ b y.1)) * v (z.val (ξ b)) ^ e) =
          (v (z.val (irredInProof_2 ξ σ b y.1)))⁻¹ by field_simp, Real.log_inv]
    _ ≤ _ := by rw [hSeqEqRange]; linarith

end CorollariesLogCotangentCondition_16

open NumberField Module MvPolynomial Arithmetic.V

theorem hderivLiftHaveI : CorollariesLogCotangentCondition_16 := by
  intro hderivLift k _ _ r ι ρ hρ ω K _ _ o ξ Φ ι' _ σ e hσ hNO
  classical
  haveI : Fintype ι' := Fintype.ofFinite ι'
  have hrel := fun b (hb : ξ b ≠ 0) => CorollariesLogCotangentCondition_16.monicEqZero Φ σ hNO b hb
  choose Y 𝒢 cs M hY using hrel
  let Yb : Fin (r + 1) → Finset (ι' × List (Fin Φ.n)) := fun b => if hb : ξ b ≠ 0 then Y b hb else ∅
  let finiteIndexInProof_69 : Fin (r + 1) → Finset K := fun b => if hb : ξ b ≠ 0 then 𝒢 b hb else ∅
  let finiteIndexInProof_74 : Fin (r + 1) → Finset k := fun b => if hb : ξ b ≠ 0 then cs b hb else ∅
  let ArithmeticActionDenCondition : Fin (r + 1) → ℕ := fun b => if hb : ξ b ≠ 0 then M b hb else 0
  let finiteSet_16 : Finset (Fin (r + 1) × (ι' × List (Fin Φ.n))) :=
    Finset.univ.biUnion fun b => (Yb b).image fun y => (b, y)
  let N : ℕ := ∑ p ∈ finiteSet_16, p.2.2.length
  let finiteSet_19 : Finset (Fin Φ.n × K) :=
    finiteSet_16.biUnion fun p => (CorollariesLogCotangentCondition_16.finiteDimensionalLeDegree Φ p.2.2 (CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ p.1 p.2.1)).toFinset
  let S' : Finset (Fin Φ.n × K) := finiteSet_19.filter fun p => Φ.D p.1 p.2 ≠ 0
  let insertUniv_3 : Finset k := insert 1 (Finset.univ.biUnion finiteIndexInProof_74)
  obtain ⟨R, hHcons_2, hR, hHcons_3, hcons⟩ := CorollariesLogCotangentCondition_16.numberFieldPos_2 insertUniv_3
  let realInProof_167 : ℕ := 1 + ∑ b, ArithmeticActionDenCondition b
  let germInProof_17 : Finset K := Finset.univ.biUnion finiteIndexInProof_69 ∪ Finset.univ.image ξ ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun l => ξ l / ξ b) ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun i => CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ b i) ∪
    finiteSet_19.biUnion fun p => {p.2, Φ.D p.1 p.2 / p.2, Φ.D p.1 p.2}
  have finsuppSingle_53 := hderivLift k r ι ρ hρ ω K o ξ Φ {p // p ∈ S'} (fun β => β.1.2) (fun β => β.1.1)
    fun β => (Finset.mem_filter.1 β.2).2
  have hsum := LogForms.MatrixDerivationCondition.mprInProof (P := fun _ => _) (Finset.range N) fun _ _ => finsuppSingle_53
  refine ⟨N, hsum.mono germInProof_17 0 fun d => ⟨d * (Real.log (realInProof_167 * hHcons_2) + Real.log R), ?_⟩⟩
  intro F _ _ hd z hz hk t ⟨T, ht⟩
  have hHbmax : ∀ b (hb : ξ b ≠ 0), ∀ g ∈ 𝒢 b hb, g ∈ z.A := fun b hb g hg =>
    hz g (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by rw [show finiteIndexInProof_69 b = 𝒢 b hb from dif_pos hb]; exact hg⟩)))))
  have hHbmax_6 : ∀ b l, ξ l / ξ b ∈ z.A := fun b l =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem (fun l => ξ l / ξ b) (Finset.mem_univ l)⟩))))
  have hIrredIdentity : ∀ b i, CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ b i ∈ z.A := fun b i =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun i => CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ b i) (Finset.mem_univ i)⟩)))
  have hHbmax_8 : ∀ p ∈ finiteSet_19, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A := fun p hp =>
    ⟨hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩))⟩
  have hHbmax_4 : ∀ b (hb : ξ b ≠ 0), ∀ y ∈ Y b hb, (b, y) ∈ finiteSet_16 := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
      rw [show Yb b = Y b hb from dif_pos hb]; exact Finset.mem_image_of_mem _ hy⟩
  have hIrredMembership : ∀ q ∈ finiteSet_16, ∀ p ∈ CorollariesLogCotangentCondition_16.finiteDimensionalLeDegree Φ q.2.2 (CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ q.1 q.2.1),
      p ∈ finiteSet_19 := fun q hq p hp => Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2 hp⟩
  let φ : k →+* F :=
    { toFun := fun c => z.val (algebraMap k K c)
      map_one' := by rw [map_one, z.valuationEqOne]
      map_mul' := fun a b => by rw [map_mul, z.algebraMapInProof_2 (hk a) (hk b)]
      map_zero' := by rw [map_zero, z.valueEqZero_2]
      map_add' := fun a b => by rw [map_add, z.addNePadicValRat (hk a) (hk b)] }
  have key : ∀ (f : F → ℝ) (v : AbsoluteValue F ℝ), (∀ x, f x = v x) → ∀ μ : ℝ, 1 ≤ μ →
      (∀ c ∈ insertUniv_3, f (z.val (algebraMap k K c)) ≤ μ) →
      ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
        Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (realInProof_167 * μ) ∧
        (IsNonarchimedean v → Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log μ) := by
    intro f v hf μ hμ hc
    obtain rfl : f = ⇑v := funext hf
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have honeImpl : v (z.val (ξ o)) = 1 := by rw [Φ.mvPolynomialInProof_35.2.1, z.valuationEqOne, map_one]
    have hb0Impl : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [honeImpl, h, map_zero] at this
      linarith
    have hMem_21 := CorollariesLogCotangentCondition_16.yMembership_31 z hb0Impl
    have hValueNeZero_22 : ξ b ≠ 0 := fun h => hb0Impl (by rw [h, z.valueEqZero_2])
    have hX := v.pos hb0Impl
    have infinitePlaceInProof_41 : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
      have h := z.algebraMapInProof_2 (hHbmax_6 b l) hMem_21
      rw [div_mul_cancel₀ _ hValueNeZero_22] at h
      have := hbmax l (Finset.mem_univ _)
      rw [h, map_mul] at this
      nlinarith
    have hcs : ∀ c ∈ cs b hValueNeZero_22, v (z.val (algebraMap k K c)) ≤ μ := fun c hc' =>
      hc c (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
        rw [show finiteIndexInProof_74 b = cs b hValueNeZero_22 from dif_pos hValueNeZero_22]; exact hc'⟩))
    obtain ⟨y, hYEqSingle, hy1, hy2⟩ := hY b hValueNeZero_22 F z (hHbmax b hValueNeZero_22) hk v μ hμ hcs infinitePlaceInProof_41
    have hq := hHbmax_4 b hValueNeZero_22 y hYEqSingle
    have hAy := fun p hp => hHbmax_8 p (hIrredMembership (b, y) hq p hp)
    have hIrredDistinct : z.val (CorollariesLogCotangentCondition_16.foldrToLinearMap Φ y.2 (CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ b y.1)) ≠ 0 := fun h => by
      rw [h, map_zero, mul_zero] at hy1
      linarith
    obtain ⟨hD, -, -⟩ := CorollariesLogCotangentCondition_16.telescope Φ z v y.2 _ hAy hIrredDistinct
    have hmemS : ∀ p ∈ CorollariesLogCotangentCondition_16.finiteDimensionalLeDegree Φ y.2 (CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ b y.1), p ∈ S' := fun p hp =>
      Finset.mem_filter.2 ⟨hIrredMembership (b, y) hq p hp, hD p hp⟩
    obtain ⟨L, hL⟩ := CorollariesLogCotangentCondition_16.subtypeEqL _ hmemS
    have hUnivEqLog : (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum =
        ((CorollariesLogCotangentCondition_16.finiteDimensionalLeDegree Φ y.2 (CorollariesLogCotangentCondition_16.irredInProof_2 ξ σ b y.1)).map
          fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum := by
      rw [← hL, List.map_map]
      rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [← List.length_map (f := Subtype.val), hL, CorollariesLogCotangentCondition_16.nilConsEq_11]
      exact Finset.single_le_sum (f := fun p : Fin (r + 1) × (ι' × List (Fin Φ.n)) => p.2.2.length)
        (fun _ _ => Nat.zero_le _) hq
    · rw [hUnivEqLog]
      have hMle : (M b hValueNeZero_22 : ℝ) ≤ realInProof_167 := by
        have h1 := Finset.single_le_sum (f := ArithmeticActionDenCondition) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        rw [show ArithmeticActionDenCondition b = M b hValueNeZero_22 from dif_pos hValueNeZero_22] at h1
        have : M b hValueNeZero_22 ≤ realInProof_167 := by show M b hValueNeZero_22 ≤ 1 + ∑ b, ArithmeticActionDenCondition b; omega
        exact_mod_cast this
      have hpos : 0 < (M b hValueNeZero_22 : ℝ) * μ := by
        by_contra h
        push_neg at h
        nlinarith [v.pos hIrredDistinct]
      have := CorollariesLogCotangentCondition_16.logBound_659 Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) hb0Impl y (hIrredIdentity b y.1)
        hAy hy1
      have differentiableOnEqExp : Real.log ((M b hValueNeZero_22 : ℝ) * μ) ≤ Real.log ((realInProof_167 : ℝ) * μ) :=
        Real.log_le_log hpos (mul_le_mul_of_nonneg_right hMle (by linarith))
      linarith
    · intro hnon
      rw [hUnivEqLog]
      exact CorollariesLogCotangentCondition_16.logBound_659 Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) hb0Impl y (hIrredIdentity b y.1)
        hAy (hy2 hnon)
  have hinf : ∀ v : InfinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (realInProof_167 * hHcons_2) := fun v =>
    let ⟨L, hL, h1, _⟩ := key v v.1 (fun _ => rfl) hHcons_2 hHcons_3 fun c hc => (hcons F φ).2 v c hc
    ⟨L, hL, h1⟩
  have hfin : ∀ w : FinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum - Real.log (w (R : F)) := by
    intro w
    have hIdealEqPosOfNeZero : 0 < w (R : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
    have hR1 : w (R : F) ≤ 1 := by
      have := (hcons F φ).1 w 1 (Finset.mem_insert_self _ _)
      rwa [map_one, map_one, one_mul] at this
    obtain ⟨L, hL, -, h2⟩ := key w w.1 (fun _ => rfl) (1 / w (R : F)) (by rw [le_div_iff₀ hIdealEqPosOfNeZero]; linarith)
      (fun c hc => by rw [le_div_iff₀ hIdealEqPosOfNeZero]; exact (hcons F φ).1 w c hc)
    refine ⟨L, hL, ?_⟩
    have := h2 fun x y => w.add_le x y
    rwa [one_div, Real.log_inv, ← sub_eq_add_neg] at this
  choose submoduleInProof_19 lamInProof_78 using hinf
  choose FrameCondition hLbImpl using hfin
  let jjImpl : Option {p // p ∈ S'} → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.1 β.1.2 / β.1.2)
  let mvPolynomialEqDet : Option {p // p ∈ S'} → Unit → F := fun β _ => β.elim 1 fun β => z.val β.1.2
  let a : ℕ → InfinitePlace F → Option {p // p ∈ S'} := fun s v => (submoduleInProof_19 v)[s]?
  let bbImpl : ℕ → FinitePlace F → Option {p // p ∈ S'} := fun s w => if w ∈ T then (FrameCondition w)[s]? else none
  let fs : ℕ → ℝ := fun s => Arithmetic.V.infinitePlaceMult jjImpl mvPolynomialEqDet (a s) (bbImpl s)
  refine ⟨∑ s ∈ Finset.range N, fs s, ⟨fs, fun s _ => ⟨a s, bbImpl s, rfl⟩, le_rfl⟩, ?_⟩
  have hs : ∀ s, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((submoduleInProof_19 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 +
      ∑ w ∈ T, ((((FrameCondition w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
        (((FrameCondition w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) ≤ fs s := by
    intro s
    simp only [fs, Arithmetic.V.infinitePlaceMult]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) ?_
    · congr 1
      cases h : (submoduleInProof_19 v)[s]? <;> simp [a, jjImpl, h]
    · rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · refine Finset.sum_le_sum fun w hw => ?_
        have rankOneInProof := Real.log_natCast_nonneg (Ideal.absNorm w.maximalIdeal.asIdeal)
        cases h : (FrameCondition w)[s]? with
        | none => simp [bbImpl, hw, h, jjImpl, mvPolynomialEqDet]
        | some β =>
          simp only [bbImpl, if_pos hw, h, jjImpl, mvPolynomialEqDet, Option.map_some, Option.getD_some, Option.elim_some]
          split_ifs <;> linarith
      · refine Function.support_subset_iff'.2 fun w hT => ?_
        simp only [bbImpl, if_neg (show w ∉ T from hT)]
        simp only [jjImpl, mvPolynomialEqDet, Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const,
          if_false, sub_zero]
  have e1 : ∑ s ∈ Finset.range N, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((submoduleInProof_19 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((submoduleInProof_19 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, CorollariesLogCotangentCondition_16.rangeEqSum_4 _ _ (lamInProof_78 v).1]
  have e2 : ∑ s ∈ Finset.range N, ∑ w ∈ T,
        ((((FrameCondition w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
          (((FrameCondition w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) =
      ∑ w ∈ T, (((FrameCondition w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (FrameCondition w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, CorollariesLogCotangentCondition_16.rangeEqSum_4 _ _ (hLbImpl w).1,
      CorollariesLogCotangentCondition_16.rangeEqSum_4 _ _ (hLbImpl w).1]
    simp
  have hInfinitePlaceMult_6 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((submoduleInProof_19 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum +
      ∑ w ∈ T, (((FrameCondition w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (FrameCondition w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ∑ s ∈ Finset.range N, fs s := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hs s
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((submoduleInProof_19 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + d * Real.log (realInProof_167 * hHcons_2) := by
    rw [← hmult, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (lamInProof_78 v).2 (Nat.cast_nonneg _)
  have hF : ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      ∑ w ∈ T, (((FrameCondition w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (FrameCondition w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) +
      ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := (hLbImpl w).2
    have h2 : ((FrameCondition w).length : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hLbImpl w).1) (Real.log_natCast_nonneg _)
    linarith
  have hSupportEqBy_6 := CorollariesLogCotangentCondition_16.logLeFinrank_5 hR T
  rw [hd] at hSupportEqBy_6
  have hc0 : 0 ≤ Real.log (realInProof_167 * hHcons_2) + Real.log R := by
    have h1 : (1 : ℝ) ≤ realInProof_167 := by exact_mod_cast (show 1 ≤ realInProof_167 by omega)
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 hHcons_3)
    linarith [Real.log_natCast_nonneg R]
  have hL1Impl := LogForms.oneLeLog_2 F
  have hlast : (d : ℝ) * (Real.log (realInProof_167 * hHcons_2) + Real.log R) ≤
      d * (Real.log (realInProof_167 * hHcons_2) + Real.log R) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) hc0) hL1Impl
  rw [ht]
  nlinarith [hI, hF, hInfinitePlaceMult_6, hSupportEqBy_6, hlast]

end Corollaries.LogCotangent
