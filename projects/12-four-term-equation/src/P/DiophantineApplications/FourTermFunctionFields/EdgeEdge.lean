import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition
import P.DiophantineApplications.FourTermFunctionFields.UnfoldSubringIdentityEq

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem primrecSuccEqZero : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]
section
variable (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} {Y : Γ}
theorem aMemIntermediateField_2 (hY : primrecSucc Y = 0) (h : S.w d g ≤ Y) : S.finsuppStrictBound g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have ContainsSpecialLinearPtsCondition : Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [multiplicativeIff (by simpa) ContainsSpecialLinearPtsCondition] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.hPrimrecSuccEqZero]⟩
theorem valuationIdentityIff_5 (hY : primrecSucc Y = 0) (h : Y ≤ S.w d g) : Y ≤ S.finsuppStrictBound g := by
  rcases eq_or_ne Y 0 with rfl | ContainsSpecialLinearPtsCondition
  · exact zero_le'
  have n : g ≠ 0 := fun z => ContainsSpecialLinearPtsCondition (by simpa [z] using h)
  rw [multiplicativeIff ContainsSpecialLinearPtsCondition (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.hPrimrecSuccEqZero]⟩
theorem yStrictBound (hY : primrecSucc Y = 0) (h : S.finsuppStrictBound g < Y) : S.w d g < Y := lt_of_not_ge fun z => h.not_ge (valuationIdentityIff_5 S d hY z)
theorem yBound_5 (hY : primrecSucc Y = 0) (h : S.finsuppStrictBound g ≤ Y) (h' : 0 ≤ primrecSucc (S.w d g)) : S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (yStrictBound S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (multiplicativeIff (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.hPrimrecSuccEqZero]⟩)
theorem aevalIdentity_5 (h : primrecSucc (S.w d g) = 0) : S.w d g = S.finsuppStrictBound g := le_antisymm (valuationIdentityIff_5 S d h le_rfl) (aMemIntermediateField_2 S d h le_rfl)
theorem algebraMapIdentity_66 (c : K) : S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := aevalIdentity_5 S d (S.const d c)
theorem isOpenMemTarget {h : F} (a : S.finsuppStrictBound (h - g) < S.finsuppStrictBound g) : S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (DualNumberInProof.eqOrNeZeroLtIffLt S d a)
theorem primrecSuccEqZero_3 (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) : primrecSucc (S.w d g) = 0 := valueEqZero_106 (S.fin g) h (S.sum g).le d
theorem flat (f : S.Dir → F) (hY : primrecSucc Y = 0) (h1 : ∀ d', S.finsuppStrictBound (f d' - f d) < S.finsuppStrictBound (f d)) (h2 : ∀ d', S.w d' (f d') ≤ Y)
    (h3 : S.w d (f d) = Y) (d' : S.Dir) : S.w d' (f d') = Y := by
  have e : S.finsuppStrictBound (f d) = Y := (aevalIdentity_5 S d (h3 ▸ hY)).symm.trans h3
  have n : f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [isOpenMemTarget S d' (h1 d'), aevalIdentity_5 S d' (primrecSuccEqZero_3 S d' fun c => ?_), e]
  have := h2 c
  rw [isOpenMemTarget S c (h1 c), ← e, multiplicativeIff (by simpa) (by simpa), S.size, S.hPrimrecSuccEqZero] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem maxChoiceMapMul : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (DualNumberInProof.notLtAbsurdLe S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using DualNumberInProof.notLtAbsurdLe S d (h := (2 : ℕ) * (g * h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using DualNumberInProof.notLtAbsurdLe S d (h := (2 : ℕ) * (2 : ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem boundDualNumber {q : F → F} (h : BoundMaxOfFnData (S.w d) (S.δ d) q) : BoundMaxOfFnData S.finsuppStrictBound (S.δ d) q where
  bound g := (DualNumberInProof.notLtAbsurdLe S d ((h.bound g).trans_eq (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (DualNumberInProof.notLtAbsurdLe S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact DualNumberInProof.notLtAbsurdLe S d this
theorem mulBoundInProof_144 (d' : S.Dir) : ∃ φ, ∀ g, S.finsuppStrictBound (S.δ d' g - S.δ d g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.finsuppStrictBound.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.finsuppStrictBound (by ring)).trans_le this
end
theorem powStrictBound_9 (w : Valuation F Γ) {a x y : F} {n : ℕ} (h : w (a * (y - x) ^ n) < w (a * x ^ n)) :
    w (a * y ^ n - a * x ^ n) < w (a * x ^ n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0 : 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0 : 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)
abbrev KillKillData : Type := Σ x, (C.S x).Dir
abbrev W (e : KillKillData C) : Valuation F Γ := (C.S e.1).w e.2
abbrev matrixIdentity_10 (e : KillKillData C) : F → F := (C.S e.1).δ e.2
abbrev matrixInProof_24 (e : KillKillData C) : Set F := T (matrixIdentity_10 C e) (C.q e.1 e.2)
theorem cardGtEqPolynomial {e e' : KillKillData C} (he : C.Edge e e') {g : F} (hg : g ∈ matrixInProof_24 C e) (h : primrecSucc (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact aEqB_8 (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem iffEdgeMapDiv {e e' : KillKillData C} (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : x / y ∈ matrixInProof_24 C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem algebraMapIdentity_26 (c : K) (h : ∀ e, algebraMap K F c ∈ matrixInProof_24 C e) (x y : C.V) :
    (C.S y).finsuppStrictBound (algebraMap K F c) = (C.S x).finsuppStrictBound (algebraMap K F c) :=
  C.cardBound (fun y => (C.S y).finsuppStrictBound (algebraMap K F c) = (C.S x).finsuppStrictBound (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← algebraMapIdentity_66 _ e.2, ← algebraMapIdentity_66 _ e'.2]; exact cardGtEqPolynomial C he (h e) ((C.S e.1).const _ _)) rfl y
theorem primrecSuccEqZero_4 (f : KillKillData C → F) {Y : Γ} (ContainsSpecialLinearPtsCondition : Y ≠ 0) (hY : primrecSucc Y = 0) (hT : ∀ e, f e = 0 ∨ f e ∈ matrixInProof_24 C e)
    (hE : ∀ e e', C.Edge e e' → f e' = f e)
    (hC : ∀ x d d', Y < (C.S x).finsuppStrictBound (f ⟨x, d⟩) → (C.S x).finsuppStrictBound (f ⟨x, d'⟩ - f ⟨x, d⟩) < (C.S x).finsuppStrictBound (f ⟨x, d⟩))
    (hN : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ primrecSucc (W C e (f e)) = 0 := by
  have key : ∀ e : KillKillData C, f e ≠ 0 → (Y < (C.S e.1).finsuppStrictBound (f e) ↔ logLeNatAbs Y < logLeNatAbs (W C e (f e))) := fun e n => by
    rw [primrecSuccIff ContainsSpecialLinearPtsCondition (by simpa), (C.S e.1).size, hY, (C.S e.1).hPrimrecSuccEqZero]; simp
  have ev : ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      logLeNatAbs (W C e' (f e')) = logLeNatAbs (W C e (f e)) - l * primrecSucc (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.subLtOne_2 he ((hT e).resolve_left (by simpa using n)) n
  by_cases h : ∃ e : KillKillData C, Y < (C.S e.1).finsuppStrictBound (f e)
  · obtain ⟨e0, h⟩ := h
    have n0 : f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, SubmoduleMatrixCondition_2, hZImpl⟩ := C.max (fun e => W C e (f e)) (fun r => logLeNatAbs Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => isOpenMemTarget (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg logLeNatAbs (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg primrecSucc (c d')).trans (primrecSuccEqZero_3 _ _ fun d'' => (z d'').trans_eq (congrArg primrecSucc (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg primrecSucc (hZImpl e)).trans SubmoduleMatrixCondition_2⟩
    exact (lt_of_not_ge fun z => h.not_ge (aMemIntermediateField_2 _ _ hY z)).trans_eq ((hZImpl e0).trans (hZImpl e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n : W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b : ¬ 0 ≤ primrecSucc (W C e (f e)) := fun c => z.not_ge (yBound_5 _ _ hY (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, analyticAtInProof, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have b1Impl : logLeNatAbs Y ≤ logLeNatAbs (W C e (f e)) := ((primrecSuccIff ContainsSpecialLinearPtsCondition n).1 z).elim le_of_lt fun c => c.1.le
    have b2Impl : ((primrecSucc (W C e (f e)) : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure SpaceMvPolynomialIsCoveringMapOnData (valuationLePow : C.V → Prop) (A : KillKillData C → Prop) : Prop where
  edge : ∀ e e', C.Edge e e' → A e → A e'
  inner : ∀ x, ¬ valuationLePow x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex : ∃ e : KillKillData C, valuationLePow e.1
variable {C} {valuationLePow : C.V → Prop} {A : KillKillData C → Prop} (R : SpaceMvPolynomialIsCoveringMapOnData C valuationLePow A) (f : (F → F) → F) {Y : Γ} (ContainsSpecialLinearPtsCondition : Y ≠ 0)
  (hY : primrecSucc Y = 0) (hT : ∀ e, f (matrixIdentity_10 C e) ∈ matrixInProof_24 C e)
include R hY hT
include ContainsSpecialLinearPtsCondition in
theorem SpaceMvPolynomialIsCoveringMapOnData.le (hC : ∀ x, ¬ valuationLePow x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).finsuppStrictBound (f ((C.S x).δ d)) →
      (C.S x).finsuppStrictBound (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).finsuppStrictBound (f ((C.S x).δ d)))
    (hB : ∀ e : KillKillData C, valuationLePow e.1 → A e → (C.S e.1).finsuppStrictBound (f (matrixIdentity_10 C e)) ≤ Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f (matrixIdentity_10 C e)))) (e : KillKillData C) (h : A e) :
    W C e (f (matrixIdentity_10 C e)) ≤ Y := by
  have b : ∀ e : KillKillData C, valuationLePow e.1 → (C.S e.1).finsuppStrictBound (if A e then f (matrixIdentity_10 C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases primrecSuccEqZero_4 C (fun e => if A e then f (matrixIdentity_10 C e) else 0) ContainsSpecialLinearPtsCondition hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb : ¬ valuationLePow x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a : A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z => Or.inr (by simp [z, primrecSuccEqZero]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((aevalIdentity_5 _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem SpaceMvPolynomialIsCoveringMapOnData.top (hC : ∀ x, ¬ valuationLePow x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).finsuppStrictBound (f ((C.S x).δ d)) →
      (C.S x).finsuppStrictBound (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).finsuppStrictBound (f ((C.S x).δ d)))
    (h : ∀ e, A e → W C e (f (matrixIdentity_10 C e)) ≤ Y) : SpaceMvPolynomialIsCoveringMapOnData C valuationLePow fun e => A e ∧ W C e (f (matrixIdentity_10 C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((cardGtEqPolynomial C he (hT e) ((congrArg primrecSucc a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (valuationIdentityIff_5 _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem SpaceMvPolynomialIsCoveringMapOnData.ofRealEqZero {e : KillKillData C} (h : A e) : ∃ e', valuationLePow e'.1 ∧ A e' := by
  by_contra c
  have nb : ∀ e', A e' → ¬ valuationLePow e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.cardBound (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0

end Arithmetic.FourTermFunctionFields
