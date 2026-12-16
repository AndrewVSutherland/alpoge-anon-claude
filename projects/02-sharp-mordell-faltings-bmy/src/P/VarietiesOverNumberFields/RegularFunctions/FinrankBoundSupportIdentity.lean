module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Variety

namespace ArithmeticCondition_346

private theorem exceptionalInProof {e e' : ℕ} {ι F : Type} [CommRing F] {t : ι → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem mvPolynomialBoundedDegree (n e : ℕ) : {H : MvPolynomial (Fin n) ℤ | Bounded e H}.Finite := by
  classical
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ : Finset (Fin n → Fin (e + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have hS : ∀ H : MvPolynomial (Fin n) ℤ, Bounded e H → ∀ m ∈ H.support, m ∈ S := by
    intro H hH m hm
    refine Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        (MvPolynomial.degreeOf_le_totalDegree H i)).trans hH.1
    · ext i
      simp
  have hc : ∀ H : MvPolynomial (Fin n) ℤ, Bounded e H → ∀ m, |H.coeff m| ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]
      positivity
  let φ : MvPolynomial (Fin n) ℤ → S → ℤ := fun H m => H.coeff m
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun m => abs_le.1 (hc H hH m)
  · intro H hH H' hHImpl h
    ext m
    by_cases hm : m ∈ S
    · exact congrFun h ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H hH m h'),
        MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H' hHImpl m h')]

private theorem finrankBound_16 (hbal : NumberFieldDimCondition) {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) : ∃ g, 𝒜.CardNatAbsCondition g := by
  choose e he using fun i j => (hbal k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
  refine ⟨q + s + ∑ i, ∑ j, e i j, by omega, fun i j => exceptionalInProof (he i j) ?_⟩
  calc e i j ≤ ∑ j, e i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, e i j :=
      Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := by omega

private theorem existsClosedsMvPolynomial_2 (boundInProof_9 : ClosedsSupportIdentityCondition) {k : Type} [Field k] [NumberField k] (V : Variety k)
    {n : ℕ} (τ : Fin n → V.K) (hτ : AlgebraicIndependent ℚ τ) (e : ℕ) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ x ∉ Z, ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → Bounded e H → IsUnitAt x (MvPolynomial.aeval τ H) := by
  obtain ⟨Z, hZImpl, h⟩ := (boundInProof_9 k V).1 ((fun H => MvPolynomial.aeval τ H) '' {H | H ≠ 0 ∧ Bounded e H})
    (((mvPolynomialBoundedDegree n e).subset fun H hH => hH.2).image _) (by
      rintro ⟨H, ⟨hH, -⟩, h0⟩
      apply hH
      have h1 : MvPolynomial.aeval τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact h0
      exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
        ((hτ.eq_zero_of_aeval_eq_zero _ h1).trans (map_zero _).symm))
  exact ⟨Z, hZImpl, fun x hx H hH he => h x hx _ ⟨H, ⟨hH, he⟩, rfl⟩⟩

private theorem aevalEqOne {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {ι : Type} [Fintype ι] (g : ι → X.functionField) (hg : ∀ j, ∀ x ∈ U, RegAt x (g j))
    (hu : ∀ x ∈ U, ∃ j, g j ≠ 0 ∧ RegAt x (g j)⁻¹) :
    ∃ c : ι → X.functionField, (∀ j, ∀ x ∈ U, RegAt x (c j)) ∧ ∑ j, c j * g j = 1 := by
  choose s hs using fun j => (rangeIffRegAt hU (g j)).2 (hg j)
  by_cases hI : Ideal.span (Set.range s) = ⊤
  · have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range s) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => X.germToFunctionField U (c j),
      fun j => (rangeIffRegAt hU _).1 ⟨c j, rfl⟩, ?_⟩
    have h2 := congrArg (X.germToFunctionField U) hc
    simpa [map_sum, map_mul, hs] using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨j, hj0, hj⟩ := hu _ (fromSpecMemU hU ⟨m, hm.isPrime⟩)
    obtain ⟨a, ha, b, hb⟩ := (regAtIffAsIdeal hU ⟨m, hm.isPrime⟩ _).1 hj
    exfalso
    apply ha
    have hab : a = b * s j := by
      apply Scheme.germToFunctionField_injective X U
      rw [map_mul, hb, hs j, inv_mul_cancel_right₀ hj0]
    rw [hab]
    exact m.mul_mem_left _ (hIm (Ideal.subset_span ⟨j, rfl⟩))

section Values
variable {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F] (P : V.Point F)

private theorem regAtEqMvPolynomial {ι : Type} (y : ι → V.K) (hy : ∀ i, RegAt P.pt (y i))
    (H : MvPolynomial ι ℤ) : RegAt P.pt (MvPolynomial.aeval y H) ∧
      P.value (MvPolynomial.aeval y H) = MvPolynomial.aeval (P.value ∘ y) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.aeval y (MvPolynomial.C a) : V.K) = algebraMap k V.K (a : k) := by simp
    refine ⟨h ▸ regAtAlgebraMap _ _, ?_⟩
    rw [h, P.schemeIdentity]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.valueIdentity_2 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRingImpl P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.mulDistinct hp.1 (hy i), hp.2]
    exact ⟨(localRingImpl P.pt).mul_mem hp.1 (hy i), rfl⟩

private theorem valueEqOne : P.value 1 = 1 := by
  have h := P.schemeIdentity 1
  rwa [map_one, map_one] at h

private theorem valueIdentity_4 {ι : Type} (s : Finset ι) (f : ι → V.K) (hf : ∀ j, RegAt P.pt (f j)) :
    RegAt P.pt (∑ j ∈ s, f j) ∧ P.value (∑ j ∈ s, f j) = ∑ j ∈ s, P.value (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := P.schemeIdentity 0
    rw [map_zero, map_zero] at h
    exact ⟨(localRingImpl P.pt).zero_mem, by simpa using h⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.valueIdentity_2 (hf j) ih.1, ih.2]
    exact ⟨(localRingImpl P.pt).add_mem (hf j) ih.1, rfl⟩

end Values

section Norms
variable (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F]
include hPL

private theorem normEqOne (w : Place F) : w.norm 1 = 1 := by
  have h := (hPL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
  have h1 := h.1
  rw [mul_one] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)

private theorem normEqZero (w : Place F) : w.norm 0 = 0 := ((hPL F).1 w 0 0).2.2.2.1.2 rfl

private theorem finsuppLeM (w : Place F) {ι : Type} (s : Finset ι) (z : ι → F) (T : ℝ)
    (hz : ∀ j ∈ s, w.norm (z j) ≤ T) (hT : 0 ≤ T) : w.norm (∑ j ∈ s, z j) ≤ w.bound 2 ^ s.card * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [normEqZero hPL w] using hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 2).1
    have h1 := ((hPL F).1 w (z j) (∑ i ∈ s, z i)).2.2.2.2
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hzjImpl := hz j (Finset.mem_insert_self j s)
    have hp : 1 ≤ w.bound 2 ^ s.card := one_le_pow₀ hb
    calc _ ≤ w.bound 2 * max (w.norm (z j)) (w.norm (∑ i ∈ s, z i)) := h1
      _ ≤ w.bound 2 * (w.bound 2 ^ s.card * T) := by
        gcongr
        exact max_le (hzjImpl.trans (le_mul_of_one_le_left hT hp)) ih'
      _ = _ := by ring

private theorem boundEqOne (w : Place F) : w.bound 1 = 1 := by
  have h := ((hPL F).2.1 w 1 1)
  rw [mul_one] at h
  have h0 : w.bound 1 ≠ 0 := by linarith [h.1]
  exact mul_right_cancel₀ h0 (h.2.1.symm.trans (one_mul _).symm)

private theorem boundIdentity (w : Place F) (N : ℕ+) (m : ℕ) : w.bound (N ^ m) = w.bound N ^ m := by
  induction m with
  | zero => simpa using boundEqOne hPL w
  | succ m ih => rw [pow_succ, ((hPL F).2.1 w _ _).2.1, ih, pow_succ]

private theorem boundBound (w : Place F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, rfl⟩ := h
  rw [((hPL F).2.1 w N c).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hPL F).2.1 w N c).1) ((hPL F).2.1 w c N).1

end Norms

private theorem logPos_41 {L y S β β₂ : ℝ} {M : ℕ} (hy : 0 < y) (hβ : 1 ≤ β) (hOneBound_49 : 1 ≤ β₂)
    (hl : |L + Real.log y| ≤ Real.log β) (hupImpl : S * y ≤ β) (hlowImpl : 1 ≤ β₂ ^ M * (β * (S * y))) :
    0 < S ∧ |L - Real.log S| ≤ Real.log (β₂ ^ M * β ^ 3) := by
  have hPowEqOneLePow_85 : 1 ≤ β₂ ^ M := one_le_pow₀ hOneBound_49
  have hSubMembership : 0 < S * y := by
    by_contra h
    push_neg at h
    have : β₂ ^ M * (β * (S * y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    linarith
  have hS : 0 < S := pos_of_mul_pos_left hSubMembership hy.le
  refine ⟨hS, ?_⟩
  have differentiableOnEqExp : Real.log S = Real.log (S * y) - Real.log y := by
    rw [Real.log_mul hS.ne' hy.ne']
    ring
  have hu : Real.log (S * y) ≤ Real.log β := Real.log_le_log hSubMembership hupImpl
  have hd : 0 < β₂ ^ M * β := by positivity
  have hl' : 0 ≤ Real.log (β₂ ^ M * β) + Real.log (S * y) := by
    rw [← Real.log_mul hd.ne' hSubMembership.ne']
    exact Real.log_nonneg (by rw [mul_assoc]; exact hlowImpl)
  have hLogEqLogNonneg_65 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hMdImpl : 0 ≤ (M : ℝ) * Real.log β₂ := mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg hOneBound_49)
  have e1 : Real.log (β₂ ^ M * β ^ 3) = M * Real.log β₂ + 3 * Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (β₂ ^ M * β) = M * Real.log β₂ + Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e2] at hl'
  rw [e1, differentiableOnEqExp]
  rw [abs_le] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

private theorem isMaxOrderIndexSetBound {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F)
    (hP : ∀ i, P.pt ∈ (𝒜.U i).1) : ∃ i, 𝒜.IsMaxOrderIndexSet P w i := by
  let m : Fin (q + 1) → ℝ := fun i => max 1 (⨆ j, w.norm (P.value (𝒜.t i j)))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hB' j => ?_⟩
  have h1 : m i' ≤ B := max_le hB (Real.iSup_le hB' (zero_le_one.trans hB))
  exact (le_ciSup (f := fun j => w.norm (P.value (𝒜.t i j))) (Set.finite_range _).bddAbove j).trans
    ((le_max_right _ _).trans ((hi i' (Finset.mem_univ _)).trans h1))

private theorem normPos_16 (hPL : NumberFieldPlaceCondition) {k : Type} [Field k] {V : Variety k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (l : V.LocalHeight) {M : ℕ} (σ : Fin M → V.K) (P : V.Point F) (w : Place F)
    (a : V.K) (c : Fin M → V.K) (mulIdentity : ℕ+) (hσ : ∀ j, RegAt P.pt (σ j)) (ha : IsUnitAt P.pt a)
    (hc : ∀ j, RegAt P.pt (c j)) (hsum : ∑ j, c j * (σ j * a) = 1)
    (hl : |l F P w + Real.log (w.norm (P.value a))| ≤ Real.log (w.bound mulIdentity))
    (hupImpl : ∀ j, w.norm (P.value (σ j * a)) ≤ w.bound mulIdentity) (hcb : ∀ j, w.norm (P.value (c j)) ≤ w.bound mulIdentity) :
    0 < ⨆ j, w.norm (P.value (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value (σ j)))| ≤ Real.log (w.bound (2 ^ M * mulIdentity ^ 3)) := by
  have bGt := (hPL F).1 w
  have hβ : 1 ≤ w.bound mulIdentity := ((hPL F).2.1 w mulIdentity 1).1
  have hOneBound_49 : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 1).1
  have hy0 : P.value a ≠ 0 := P.valueIff.2 ha
  have hy : 0 < w.norm (P.value a) :=
    lt_of_le_of_ne (bGt (P.value a) 0).2.2.1 (fun h => hy0 ((bGt (P.value a) 0).2.2.2.1.1 h.symm))
  have hnorm : ∀ j, w.norm (P.value (σ j * a)) = w.norm (P.value (σ j)) * w.norm (P.value a) := fun j => by
    rw [P.mulDistinct (hσ j) ha.2.1, (bGt _ _).1]
  have hMvPolynomialIdentity_18 : ∀ j, w.norm (P.value (σ j)) ≤ ⨆ j, w.norm (P.value (σ j)) :=
    fun j => le_ciSup (f := fun j => w.norm (P.value (σ j))) (Set.finite_range _).bddAbove j
  have hS0 : 0 ≤ ⨆ j, w.norm (P.value (σ j)) := Real.iSup_nonneg fun j => (bGt _ 0).2.2.1
  have hNormIdentity : (⨆ j, w.norm (P.value (σ j))) * w.norm (P.value a) ≤ w.bound mulIdentity :=
    (le_div_iff₀ hy).1 (Real.iSup_le (fun j => (le_div_iff₀ hy).2 (hnorm j ▸ hupImpl j))
      (div_nonneg (zero_le_one.trans hβ) hy.le))
  have hlowImpl : 1 ≤ w.bound 2 ^ M * (w.bound mulIdentity * ((⨆ j, w.norm (P.value (σ j))) * w.norm (P.value a))) := by
    have hreg : ∀ j, RegAt P.pt (c j * (σ j * a)) :=
      fun j => (localRingImpl P.pt).mul_mem (hc j) ((localRingImpl P.pt).mul_mem (hσ j) ha.2.1)
    have h1 := (valueIdentity_4 P Finset.univ _ hreg).2
    rw [hsum, valueEqOne] at h1
    have h2 := finsuppLeM hPL w Finset.univ (fun j => P.value (c j * (σ j * a)))
      (w.bound mulIdentity * ((⨆ j, w.norm (P.value (σ j))) * w.norm (P.value a))) (fun j _ => by
        rw [P.mulDistinct (hc j) ((localRingImpl P.pt).mul_mem (hσ j) ha.2.1), (bGt _ _).1, hnorm j]
        exact mul_le_mul (hcb j) (mul_le_mul_of_nonneg_right (hMvPolynomialIdentity_18 j) hy.le)
          (mul_nonneg (bGt _ 0).2.2.1 hy.le) (zero_le_one.trans hβ)) (by positivity)
    rw [← h1, normEqOne hPL w, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h := logPos_41 hy hβ hOneBound_49 hl hNormIdentity hlowImpl
  rw [((hPL F).2.1 w _ _).2.1, boundIdentity hPL w, boundIdentity hPL w]
  exact h

private theorem lamFinrank_2 (hPL : NumberFieldPlaceCondition) {k : Type} [Field k] [NumberField k] {F : Type} [Field F]
    [NumberField F] [Algebra k F] {M : ℕ} (x : Fin M → F) (lam : Place F → ℝ) (N : ℕ+)
    (h : ∀ w, 0 < ⨆ j, w.norm (x j) ∧ |lam w - Real.log (⨆ j, w.norm (x j))| ≤ Real.log (w.bound N)) :
    |(∑ᶠ w, lam w) / finrank k F - Height.logHeight x / finrank k F| ≤ 2 * finrank ℚ k * Real.log (N : ℕ) := by
  classical
  have bGt := hPL F
  obtain ⟨j0Impl, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w : Place F := Sum.inl (Classical.arbitrary _)
    have h0 : (⨆ j, w.norm (x j)) ≤ 0 :=
      Real.iSup_le (fun j => by rw [hcon j, normEqZero hPL w]) le_rfl
    linarith [(h w).1]
  have hx : x ≠ 0 := fun h0 => hj0 (congrFun h0 j0Impl)
  have hSfinImpl : (Function.support fun w : Place F => Real.log (⨆ j, w.norm (x j))).Finite := by
    have hE : ∀ j, {w : Place F | x j ≠ 0 ∧ w.norm (x j) ≠ 1}.Finite := fun j => by
      by_cases hj : x j = 0
      · simp [hj]
      · exact (bGt.2.2.1 (x j) hj).1.subset fun w hw => hw.2
    refine (Set.finite_iUnion hE).subset fun w hw => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
    have hle : ∀ j, w.norm (x j) ≤ 1 := fun j => by
      by_cases hj : x j = 0
      · rw [hj, normEqZero hPL w]
        exact zero_le_one
      · exact (hno j hj).le
    have h1 : (⨆ j, w.norm (x j)) = 1 := le_antisymm (Real.iSup_le hle zero_le_one)
      (le_ciSup_of_le (f := fun j => w.norm (x j)) (Set.finite_range _).bddAbove j0Impl (hno j0Impl hj0).ge)
    exact hw (by simp only [h1, Real.log_one])
  have inlInr : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB := (bGt.2.2.1 _ inlInr).1
  have hunitInProof_5 : ∀ w : Place F, w ∉ {w : Place F | w.norm ((N : ℕ) : F) ≠ 1} → Real.log (w.bound N) = 0 := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_not] at hw
    simp [Place.bound, hw]
  set d : Place F → ℝ := fun w => lam w - Real.log (⨆ j, w.norm (x j)) with hd
  have hdB : Function.support d ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    have := (h w).2
    rw [hunitInProof_5 w hno] at this
    exact hw (abs_nonpos_iff.1 this)
  have hStepEqLeISup : (Function.support fun w : Place F => Real.log (w.bound N)) ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    exact hw (hunitInProof_5 w hno)
  have hsplit : (∑ᶠ w, lam w) = (∑ᶠ w, d w) + ∑ᶠ w : Place F, Real.log (⨆ j, w.norm (x j)) := by
    rw [← finsum_add_distrib ((hB.toFinset.finite_toSet).subset hdB) hSfinImpl]
    exact finsum_congr fun w => by simp [hd]
  have hsum : |∑ᶠ w, d w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
    rw [← bGt.2.2.2.1 N, finsum_eq_sum_of_support_subset _ hdB, finsum_eq_sum_of_support_subset _ hStepEqLeISup]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (h w).2)
  rw [bGt.2.2.2.2 (Fin M) x hx, hsplit, ← sub_div, add_sub_cancel_right, abs_div, Nat.abs_cast]
  have hLogBound_38 : 0 ≤ Real.log (N : ℕ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank ℚ k F]
    push_cast
    ring

end ArithmeticCondition_346

open ArithmeticCondition_346 in
theorem finrankBoundSupportIdentity : ArithmeticCondition_346 := by
  intro hPL hMulLeExp_5 hbal logHeightInProof_8 hWC boundInProof_9 G hBC k _ _ V A l M σ hl hσ hvInProof
  obtain ⟨q, s, 𝒜, hNeInProof, hA⟩ := hMulLeExp_5 k V Unit fun _ => A
  choose a ha using hA ()
  obtain ⟨g, hg⟩ := finrankBound_16 hbal 𝒜
  have hCoeffBound_5 : ∀ x, x ∉ A.supportIdentity_2 → IsUnitAt x (A.eqn x) := fun x hx => not_not.1 hx
  have hkeyImpl : ∀ i j x, σ j * a i = σ j * A.eqn x * (a i / A.eqn x) := fun i j x => by
    have he := A.eqnNeZero x
    field_simp
  have hAdjoinRootIdentity : ∀ i j, ∀ x ∈ (𝒜.U i).1, RegAt x (σ j * a i) := fun i j x hx => by
    rw [hkeyImpl i j x]
    have h := hσ j x
    rw [pow_one] at h
    exact (localRingImpl x).mul_mem h (ha i x hx).2.1
  have hunit : ∀ i, ∀ x ∈ (𝒜.U i).1, ∃ j, σ j * a i ≠ 0 ∧ RegAt x (σ j * a i)⁻¹ := fun i x hx => by
    obtain ⟨j, hj⟩ := hvInProof x
    have h := hj.mul (ha i x hx)
    rw [← hkeyImpl i j x] at h
    exact ⟨j, h.1, h.2.2⟩
  have nonnegativeLeMax : ∀ i, ∃ c : Fin M → V.K, (∀ j, ∀ x ∈ (𝒜.U i).1, RegAt x (c j)) ∧
      ∑ j, c j * (σ j * a i) = 1 := fun i => by
    obtain ⟨x, hx⟩ := hNeInProof i
    have : Nonempty (𝒜.U i).1 := ⟨⟨x, hx⟩⟩
    exact aevalEqOne (𝒜.U i).2 (fun j => σ j * a i) (hAdjoinRootIdentity i) (hunit i)
  choose c hc logInProof_168 using nonnegativeLeMax
  choose submoduleMatrix hN1 using fun i => hWC k V A l (𝒜.U i) (a i) s (𝒜.t i) hl (ha i) (𝒜.coordinates i)
    (factorial (G g))
  choose N2 hN2 using fun i j => logHeightInProof_8 k V (Fin s) (𝒜.t i) (σ j * a i) ((𝒜.coordinates i _).1 (hAdjoinRootIdentity i j))
    (factorial (G g))
  choose onePoint_2 hPowBound_4 using fun i j => logHeightInProof_8 k V (Fin s) (𝒜.t i) (c i j) ((𝒜.coordinates i _).1 (hc i j))
    (factorial (G g))
  obtain ⟨mulIdentity, hMulIdentityEqSqrt⟩ : ∃ mulIdentity : ℕ+, mulIdentity = ∏ i, (submoduleMatrix i * ∏ j, (N2 i j * onePoint_2 i j)) := ⟨_, rfl⟩
  have hd1Impl : ∀ i, submoduleMatrix i ∣ mulIdentity := fun i => hMulIdentityEqSqrt ▸
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => submoduleMatrix i * ∏ j, (N2 i j * onePoint_2 i j)) (Finset.mem_univ i))
  have symbolInProof_8 : ∀ i j, N2 i j * onePoint_2 i j ∣ mulIdentity := fun i j => hMulIdentityEqSqrt ▸
    (Finset.dvd_prod_of_mem (fun j => N2 i j * onePoint_2 i j) (Finset.mem_univ j)).trans ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => submoduleMatrix i * ∏ j, (N2 i j * onePoint_2 i j)) (Finset.mem_univ i)))
  obtain ⟨SubmoduleMatrixCondition_2, hZ1, hBoundInProof_14⟩ := (boundInProof_9 k V).2.1 A
  obtain ⟨CardCondition_7, hPowEqLeTrans_7, hCardConditionIndependent⟩ := existsClosedsMvPolynomial_2 boundInProof_9 V 𝒜.τ 𝒜.independent (G g)
  let DerivationMvPowerSeriesCondition : Fin (q + 1) → Closeds V.X := fun i => ⟨((𝒜.U i).1 : Set V.X)ᶜ, (𝒜.U i).1.isOpen.isClosed_compl⟩
  have hZ2 : ∀ i, DerivationMvPowerSeriesCondition i ≠ ⊤ := fun i h => by
    obtain ⟨x, hx⟩ := hNeInProof i
    have hx' : x ∈ (DerivationMvPowerSeriesCondition i : Set V.X) := by
      rw [h, Closeds.coe_top]
      trivial
    exact hx' hx
  obtain ⟨Z, hZImpl, hZLePow⟩ := (boundInProof_9 k V).2.2 (Option (Option (Fin (q + 1))))
    (fun o => o.elim SubmoduleMatrixCondition_2 fun o' => o'.elim CardCondition_7 DerivationMvPowerSeriesCondition) (by rintro (_ | _ | i); exacts [hZ1, hPowEqLeTrans_7, hZ2 i])
  refine ⟨Z, 2 ^ M * mulIdentity ^ 3, 2 * finrank ℚ k * Real.log ((2 ^ M * mulIdentity ^ 3 : ℕ+) : ℕ), hZImpl, ?_⟩
  intro F _ _ _ P hAddLeZ
  have hmem : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hAddLeZ (hZLePow (some (some i)) h)
  have hsupp : P.pt ∉ A.supportIdentity_2 := fun h => hAddLeZ (hZLePow none (hBoundInProof_14 h))
  have hgen : ¬ Exceptional (G g) (P.value ∘ 𝒜.τ) := by
    rintro ⟨H, hH0, boundedDegree_138, hH⟩
    have hu := hCardConditionIndependent P.pt (fun h => hAddLeZ (hZLePow (some none) h)) H hH0 boundedDegree_138
    have hτ : ∀ b, RegAt P.pt (𝒜.τ b) :=
      fun b => (𝒜.coordinates 0 _).2 (Algebra.subset_adjoin ⟨_, rfl⟩) _ (hmem 0)
    exact (P.valueIff.2 hu) ((regAtEqMvPolynomial P 𝒜.τ hτ H).2.trans hH)
  have hbest := (hBC g k V q s 𝒜 hg F P hmem).resolve_left hgen
  have hE := hCoeffBound_5 _ hsupp
  have hRevIdentity : ∀ j, RegAt P.pt (σ j) := fun j => by
    have h := (localRingImpl P.pt).mul_mem (hσ j P.pt) hE.2.2
    rwa [pow_one, mul_inv_cancel_right₀ (A.eqnNeZero _)] at h
  have hOverBound : ∀ w : Place F, 0 < ⨆ j, w.norm (P.value (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value (σ j)))| ≤ Real.log (w.bound (2 ^ M * mulIdentity ^ 3)) := by
    intro w
    obtain ⟨i, hi⟩ := isMaxOrderIndexSetBound 𝒜 P w hmem
    have hti := hbest w i hi
    have hRegAtEqSubsetAdjoin : ∀ j, RegAt P.pt (𝒜.t i j) :=
      fun j => (𝒜.coordinates i _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hmem i)
    have hau : IsUnitAt P.pt (a i) := by
      have h := (ha i _ (hmem i)).mul hE
      rwa [div_mul_cancel₀ _ (A.eqnNeZero _)] at h
    have hpos : 0 < w.bound mulIdentity := zero_lt_one.trans_le ((hPL F).2.1 w mulIdentity 1).1
    refine normPos_16 hPL l σ P w (a i) (c i) mulIdentity hRevIdentity hau (fun j => hc i j _ (hmem i)) (logInProof_168 i) ?_
      (fun j => ?_) (fun j => ?_)
    · exact (hN1 i F P w (hmem i) hsupp hti).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hPL F).2.1 w _ 1).1) (boundBound hPL w (hd1Impl i)))
    · exact (hN2 i j F P w hRegAtEqSubsetAdjoin hti).2.trans
        (boundBound hPL w ((dvd_mul_right _ _).trans (symbolInProof_8 i j)))
    · exact (hPowBound_4 i j F P w hRegAtEqSubsetAdjoin hti).2.trans
        (boundBound hPL w ((dvd_mul_left _ _).trans (symbolInProof_8 i j)))
  exact ⟨fun w => (hOverBound w).2, lamFinrank_2 hPL (P.value ∘ σ) (l F P) _ hOverBound⟩

end Arithmetic.CompleteVarieties
