import P.DiophantineApplications.DirectionalValuations.AnalyticAtIdentity
import P.DiophantineApplications.DirectionalValuations.InlPrimrecSucc2

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem primrecSuccIdentity_5 {w : Valuation F Γ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (w (a / b)) = primrecSucc (w a) - primrecSucc (w b) := by
  have := primrecSuccIdentity (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega

theorem maxIdentityEq (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  obtain ⟨n, hn⟩ := existsExistsMemEqSupUniv_2 w u
  rw [← hn, ← (maxIdentity_3 (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using maxIdentity_3.1 hn (σ j)]; simp

theorem nonnegativeIff_2 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) :
    pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u ↔ ∃ k l, w (analyticAtIdentity D u (σ 0) (σ 1) 0) < w (analyticAtIdentity D u k l 0) ∧
      w (analyticAtIdentity D u (σ 2) (σ 3) 0) < w (analyticAtIdentity D u k l 0) := by
  obtain ⟨n, hn⟩ := existsExistsMemEqSupUniv_2 w u
  have c0 : 0 < w ((u 0 / u n) ^ 2) := zero_lt_iff.2 (by simp [hu])
  have e : ∀ i j, pp D w u i j = w (analyticAtIdentity D u i j 0) * w ((u 0 / u n) ^ 2) := fun i j => by
    rw [unfoldMapPowEq hn, ← map_mul]; congr 1; unfold analyticAtIdentity; field_simp [hu 0, hu n]
  have p : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [maxIdentityEq]; rfl
  unfold pairedWronskianRatio maxWronskianRatio
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]

theorem nonnegativeStrictBound_2 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DualNumberInProof 2 K F D) (d : S.Dir) (σ : Equiv.Perm (Fin 4))
    (h : pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < maxWronskianRatio D S.finsuppStrictBound u) : pairedWronskianRatio D (S.w d) (u ∘ σ) < maxWronskianRatio D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (nonnegativeIff_2 hu _ σ).1 h
  (nonnegativeIff_2 hu _ σ).2 ⟨k, l, DualNumberInProof.eqOrNeZeroLtIffLt S d a, DualNumberInProof.eqOrNeZeroLtIffLt S d b⟩

theorem iffEqOrNeInvNeZero {L : List F} {w w' : Valuation F Γ} (t : ∀ g ∈ univImage 400 L, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F}
    (ha : a ∈ univImage 200 L) (hb : b ∈ univImage 200 L) : w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | b0Impl
  · simp
  have := t _ (mulMemUnivImage (inv_ne_zero b0Impl) (univImageMembership_2 hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this

theorem nonnegativeIff {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ : F → F}
    (t : ∀ g ∈ algebraMapIff D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ : Equiv.Perm (Fin 4)) :
    pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u ↔ pairedWronskianRatio D w' (u ∘ σ) < maxWronskianRatio D w' u := by
  have m := fun i j => univImageInclusion (M := 200) (by norm_num) (aMemSubring (D := D) δ hu i j 0)
  simp only [nonnegativeIff_2 hu, ← not_le, iffEqOrNeInvNeZero t (m _ _) (m _ _)]

theorem maxBound_6 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E E' : F) :
    isUnitIffEval w (u ∘ σ) E ≤ max (isUnitIffEval w (u ∘ σ) (E - E')) (isUnitIffEval w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [prodIdentity_10]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem smallDualNumberLt [CharZero K] (S : DualNumberInProof 2 K F D) : S.finsuppStrictBound 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using DualNumberInProof.eqOrNeZeroLtIffLt S d (g := 2) (h := 1) (by simpa using s0)⟩

theorem subIffLeExp [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : SubmonoidEndCondition_2) {u : Fin 4 → F} (s : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {q0 q}
    (b : ∃ t, FieldCharZeroCharZeroQuotData S t) (h0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (h : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (ty : IrreducibleAlgebraicNumbersCondition u S q ∅)
    (d : S.Dir) : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u ∧ SubmoduleCondition D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := smallDualNumberLt S
  have subIsSymm := hS K F D u s _ _ _ s0 S.subgroupEquivIdentity h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have smImpl : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form : ∀ σ : Equiv.Perm (Fin 4), ∃ (τ : Equiv.Perm (Fin 4)) (E : F), τ 0 = 0 ∧
      GamEquivCondition D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, primrecSucc Y = 0 ∧ isUnitIffEval (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < dEqAdd D S.finsuppStrictBound S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [normedFieldEqNorm, dif_pos h', prodIdentity_10, h'.choose_spec.1, ← prodIdentity_10] at y
    exact ⟨σ⁻¹ * h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have eXImpl : dEqAdd D (S.w d) (S.δ d) u = dEqAdd D S.finsuppStrictBound S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.finsuppStrictBound _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact aEqB_8 sd.1 subIsSymm.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.hPrimrecSuccEqZero]))
  constructor <;> intro σ E hEImpl <;> obtain ⟨τ, E', t0, i', Y, hRatFuncIdentity, y1Impl, y2⟩ := form σ <;>
    refine (maxBound_6 _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.cardLeFactorial σ) S _ _ b h0 h d τ E E' t0 hEImpl i').trans_lt (by rw [subIsSymm.2.1]; exact smImpl s0 subIsSymm.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold isUnitIffEval at y1Impl ⊢
    rw [← map_pow] at y1Impl ⊢
    generalize (_ : F) ^ 7 = G at y1Impl ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have ContainsSpecialLinearPtsCondition : Y ≠ 0 := fun z => n (by simpa [z] using y1Impl)
    rw [multiplicativeIff (by simpa) ContainsSpecialLinearPtsCondition] at y1Impl ⊢
    rw [S.size] at y1Impl
    exact y1Impl.imp_right fun c => ⟨c.1, by rw [hRatFuncIdentity, S.hPrimrecSuccEqZero]⟩
  · exact (((hN K F D _ (s.cardLeFactorial σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E hEImpl).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact smImpl (s2 d) sd.1)
  · exact y1Impl.trans_lt (eXImpl ▸ y2)

theorem primrecSuccEqZero_2 {S : DualNumberInProof 2 K F D} {q : F → F} {B : Set F} {d : S.Dir} (h : SubalgebraBaseCondition S q B d) {a : F} (ha : a ∈ B) :
    primrecSucc (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [primrecSucc]
  have := primrecSuccIdentity_5 (w := S.w d) one_ne_zero n
  rw [map_one, normRightCongrRight, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega

end Arithmetic.LevelSeven
