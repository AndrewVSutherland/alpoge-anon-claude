import P.EffectiveAbelianVarieties.ComputableUniformBounds.MvPolynomialCardCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.SizeInrMemDisjSum
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense
import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableFactorialCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FieldIdentity
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K IsLeftHeightTheory ModelTranscendentalCondition MvPolynomial Height Module Function Set

variable {g N c k r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F Λ : Type} [Field F] [NumberField F] {i : F →+* ℂ}
  {t : Λ → V (Fin g)} {x : Λ → toLexInProof (Fin g) N → F} {μ : ℝ} {f : Option (Fin g) → toLexInProof (Fin g) N}

theorem twoDvdRightNeZeroOfMul (N₀ : N ≠ 0) (hN : Even N) : MatrixTangentCondition g N := fun Ω h a z => by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : m ≠ 0 := right_ne_zero_of_mul N₀
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  let s (u : Fin 2) : Fin (2 * m) := ⟨u * m, Nat.mul_lt_mul_of_pos_right u.2 m₀.bot_lt⟩
  have e (b : toLexInProof (Fin g) 2) : mvPolynomialEqAeval (s ∘ b.1, s ∘ b.2) = mvPolynomialEqAeval b := by ext <;> simp [mvPolynomialEqAeval, s, mul_div_mul_right _ _ m₁]
  refine fieldIdentity_3 g Ω h a (_root_.funext fun I => Eq.trans ?_ (congrFun z fun j => (s ∘ (I j).1, s ∘ (I j).2)))
  exact congrArg Matrix.det (Matrix.ext fun j l => by simp only [Matrix.submatrix_apply, fieldIdentity, Matrix.of_apply, e])

variable (N Ω f) in
def LinearIndependentCondition : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (valuationIdentity_4 N Ω a ∘ f) Q = 0) → Q = 0

theorem existsValuationIdentityFieldIdentity (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (hN : Even N) : ∃ f, LinearIndependentCondition N Ω f :=
  qEqZero (p := valuationIdentity_4 N Ω) (fieldIdentity N Ω) (ofFiniteSecGt h hN id) (fun n Q => leftNeZeroOfMulRightNeZeroOfMul g N n Ω Q h)
    fun a => ne_iff.1 (twoDvdRightNeZeroOfMul N₀ hN Ω h a)

variable (N Ω t k) in
def AddLeAddLeftCondition : Prop := ∀ (Q : MvPolynomial (toLexInProof (Fin g) N) ℂ) n, n ≤ k → Q.IsHomogeneous n →
  (∀ l, eval (valuationIdentity_4 N Ω (t l)) Q = 0) → ∀ a, eval (valuationIdentity_4 N Ω a) Q = 0

theorem AddLeAddLeftCondition.specIffMvPolynomial (dense : AddLeAddLeftCondition N k Ω t) (hk : denseInProof g N ≤ k) (h : subringMvPolynomial Ω) (N₀ : N ≠ 0)
    (hN : Even N) (free : LinearIndependentCondition N Ω f) (hx : ∀ l, IdealSpanCondition i (x l) (valuationIdentity_4 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) : ∃ ρ : toLexInProof (Fin g) N → (Fin (denseInProof g N) → Option (Option (Fin g))) → F,
      logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ denseInProof_4 g N * (μ + finrank ℚ F) ∧ ∀ b ∉ range f,
        (∀ a, eval (valuationIdentity_4 N Ω a) (map i (kerEqIdeal f b (ρ b))) = 0) ∧
          ∃ a, eval (valuationIdentity_4 N Ω a) (pderiv b (map i (kerEqIdeal f b (ρ b)))) ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : toLexInProof (Fin g) N → Option (Option (Fin g)) → _, E = fun b o => o.elim b f := ⟨_, rfl⟩
  choose Q Q₀ hQ hvImpl using fun b => isHomogeneousIffClosure h hN N₀ (E b)
  rw [denseInProof_4]
  generalize denseInProof g N = d at *
  choose R hR hw hs using fun b =>
    evalNeZero_9 (ofFiniteSecGt h hN (E b)) none (by subst hE; exact free) _ (Q b) (Q₀ b) (hQ b) (hvImpl b)
  choose ρ realInProof_37 impCastHomEq hPowEqOne_3 hLeTransIdentity_14 using fun b => evalLeCard i (q := fun a => valuationIdentity_4 N Ω a ∘ E b) (t := t)
    (x := fun l => x l ∘ E b) μ₀ (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ E b) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (low l)) (fun u hu a => by
      have := dense _ _ hk (isHomogeneousInProof_4 (f := f) b u)
      simp only [kerEqIdeal, map_sum, map_mul, map_prod, eval_C, eval_X] at this
      subst hE
      exact this hu a) (hR b) (hw b) (hs b)
  subst hE
  refine ⟨ρ, ((logHeightBound_9 ρ hPowEqOne_3).trans (Finset.sum_le_sum fun b _ => hLeTransIdentity_14 b)).trans ?_, fun b hb => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow]
    generalize (g + 2) ^ d = n
    generalize N ^ g * N ^ g = s
    push_cast
    nlinarith [show (0 : ℝ) ≤ s * n * (n * μ + d * finrank ℚ F) by positivity,
      show (0 : ℝ) ≤ d * (μ + finrank ℚ F) by positivity]
  · have e : map i (kerEqIdeal f b (ρ b)) =
        rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [kerEqIdeal, map_sum, map_mul, map_prod, rename_C, rename_X, map_C, map_X]
    simp only [e, eval_rename, evalIdentity_59 hb]
    exact ⟨realInProof_37 b, impCastHomEq b⟩

theorem AddLeAddLeftCondition.aevalIdentity_16 (dense : AddLeAddLeftCondition N k Ω t) (h : subringMvPolynomial Ω) (hN : Even N) (free : LinearIndependentCondition N Ω f)
    (hx : ∀ l, IdealSpanCondition i (x l) (valuationIdentity_4 N Ω (t l))) {D : MvPolynomial (toLexInProof (Fin g) N) F} {d T : ℕ}
    (hD : D.IsHomogeneous d) (D₀ : ∃ a, eval (valuationIdentity_4 N Ω a) (map i D) ≠ 0) (hk : T + d ≤ k) :
    IsLeftHeightTheory.OverValuationCondition_2 r T f {y | y ∈ range x ∧ eval y D ≠ 0} := fun S hS hH => by
  by_contra! all
  choose! w hw using fun H m => (hH H m).2
  refine Finset.prod_ne_zero_iff.2 (fun H m => (hH H m).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine IsWeightedHomogeneousSingleCondition.evalEqZero_24 (S := (· ∘ f) '' {y | y ∈ range x ∧ eval y D ≠ 0}) (T := univ)
    (fun Q n hn hQ z y _ => ?_) ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd S _).trans hS)
    (fun u hu => ?_) (fun j l => y (j, l)) fun _ => mem_univ _
  · have hom := hQ.rename_isHomogeneous (f := f)
    rw [map_injective i i.injective ((free _ n (hQ.map i) fun a => by_contra fun ne => ?_).trans (map_zero _).symm),
      map_zero]
    obtain ⟨a, ha⟩ := evalNeZero_20 h hN id (hom.map i) (hD.map i)
      ⟨a, by rwa [map_rename, eval_rename]⟩ D₀
    refine ha (dense _ _ (by omega) ((hom.map i).mul (hD.map i)) (fun l => ?_) a)
    rw [← map_mul, (hx l).evalEqZero_9 (hom.mul hD), map_mul, eval_rename]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => z _ ⟨_, ⟨⟨l, rfl⟩, ne⟩, rfl⟩)
  · choose y hy e using hu
    obtain ⟨H, m, z⟩ := all y hy
    rw [map_prod]
    exact Finset.prod_eq_zero m (by simpa only [← e, comp_apply] using z)

def denseInProof_8 (g N r : ℕ) : ℕ := depthBoundDepth (denseInProof_4 g N) g N + r * N ^ (2 * g) + r + denseInProof_4 g N + 1

def boundInProof_2 (e : ℕ → ℕ) (g N r : ℕ) : ℕ := bound e (denseInProof_8 g N r) + (N ^ (2 * g) + 1) * denseInProof g N

def denseInProof_10 (g N : ℕ) : ℕ := (depthBoundDepth (denseInProof_4 g N) g N + 1) * denseInProof_4 g N + 1

theorem AddLeAddLeftCondition.logHeightBound_16 {e : ℕ → ℕ} {s : ℕ → ℝ} {τ : ℝ} (dense : AddLeAddLeftCondition N (boundInProof_2 e g N r) Ω t)
    (algebraicIndependentIdentity : MvPolynomialCardCondition_27 F e s) (hτ : ∀ m < bound e (denseInProof_8 g N r), s m ≤ τ) (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N c) (h : subringMvPolynomial Ω)
    (N₀ : N ≠ 0) (hN : Even N) (hx : ∀ l, IdealSpanCondition i (x l) (valuationIdentity_4 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) {y : toLexInProof (Fin g) N → F} (hy : IdealSpanCondition i y (intermediateFieldInProof_3 N Ω)) :
    r * (logHeight y - c * finrank ℚ F) ≤ denseInProof_10 g N * (μ + finrank ℚ F) + τ := by
  classical
  obtain ⟨f, free⟩ := existsValuationIdentityFieldIdentity h N₀ hN
  obtain ⟨ρ, hz, hρ⟩ := dense.specIffMvPolynomial (le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) h N₀ hN free
    hx μ₀ low
  have hk : denseInProof g N ≤ denseInProof_4 g N := Nat.le_add_left _ _
  rw [boundInProof_2] at dense
  generalize denseInProof g N = d at ρ hz hρ hk dense
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have hZImpl : Fintype.card (toLexInProof (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ depthBoundDepth (denseInProof_4 g N) g N := by
    rw [Fintype.card_prod, cardEqPts, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hom (b) := isHomogeneousInProof_4 (f := f) b (ρ b)
  have main := mulLeCard_11 (n := denseInProof_8 g N r) (r := r) (R := existsMvPolynomialAeval_3 d f) (z := fun s : _ × _ => ρ s.1 s.2)
    (η := logHeight y - c * finrank ℚ F) algebraicIndependentIdentity inj (by rw [cardEqPts, denseInProof_8]; omega) (by rw [denseInProof_8]; omega)
    (fun b _ => isLeftInProof (by rw [denseInProof_8]; omega) b) μ₀ (by
      rintro _ ⟨⟨l, rfl⟩, ne⟩
      rw [map_prod, Finset.prod_ne_zero_iff] at ne
      have z (b) (hb : b ∉ range f) := And.intro (((hx l).evalEqZero_9 (hom b)).1 ((hρ b hb).1 _))
        (ne ⟨b, hb⟩ (Finset.mem_univ _))
      simp only [pderivGt_3]
      refine ⟨rangeValuationIdentityGt z, low l, fun v hvImpl => ?_⟩
      obtain ⟨κ, hκ, q⟩ := hx l
      have := submatrixIdentity_8 i hκ z hvImpl (fieldIdentity N Ω (t l)) fun b hb j => by
        rw [← q, ← pderivGt_2]
        exact leftNeZeroOfMulRightNeZeroOfMul g N d Ω _ h ((hom b).map i) (hρ b hb).1 _ j
      have := mvPolynomialInProof_4 F i Ω (t l) y _ _ h hy (hx l)
        ⟨_, fun o => twoDvdRightNeZeroOfMul N₀ hN Ω h (t l) (this.trans (by rw [o, zero_smul])), this⟩
      rw [Fintype.card_option, Fintype.card_fin]
      push_cast
      linarith)
    (dense.aevalIdentity_16 h hN free hx (IsHomogeneous.prod Finset.univ (fun b : {b // b ∉ range f} =>
      pderiv b.1 (kerEqIdeal f b.1 (ρ b))) _ fun b _ => (hom b).pderiv)
      ((ofFiniteSecGt h hN id {b // b ∉ range f} _ fun b => ⟨⟨_, ((hom b).map i).pderiv⟩, (hρ b b.2).2⟩).imp
        fun a ha => by simpa only [map_prod, Finset.prod_ne_zero_iff, ← pderiv_map, comp_id] using fun b _ => ha b) (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← cardEqPts]
      exact add_le_add_right (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans le_self_add) (Nat.sub_le _ _)) _)) hτ
  have := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 hZImpl) 1) hz (logHeight_nonneg _) (by positivity)
  rw [denseInProof_10]
  push_cast
  linarith [show (0 : ℝ) ≤ finrank ℚ F by positivity]

end ExplicitAbelianVarieties
