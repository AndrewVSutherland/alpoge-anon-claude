import P.DiophantineApplications.DirectionalValuations.PrimrecSuccEqZero
import P.DiophantineApplications.DirectionalValuations.ArithmeticLevelSevenCondition

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuationIdentityLePrimrecSucc_5 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : primrecSucc (v (u n)) = primrecSucc (maxCoordinateValuation v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (f : ∀ i, valuationIdentity v u i = 0 ∨ 7 ≤ valuationIdentity v u i) (n0 : analyticAtIdentity D u i j n ≠ 0) :
    valuationIdentity v u i + valuationIdentity v u j - 7 ≤ primrecSucc (v (analyticAtIdentity D u i j n)) := by
  have starIdentitySubEqAddNeg : subringIdentity D (u i / u j) ≠ 0 := fun z => n0 (by simp [analyticAtIdentity, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => starIdentitySubEqAddNeg (by simp [subringIdentity, z])
  have tendstoGtAtTop := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → primrecSucc (v (a * b)) = primrecSucc (v a) + primrecSucc (v b) := fun a b ha hb => by
    rw [map_mul, primrecSuccIdentity (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → primrecSucc (v (a ^ k)) = k * primrecSucc (v a) := fun a k ha => by
    rw [map_pow, primrecSuccIdentity_2 (by simpa)]
  have a1 := M _ _ tendstoGtAtTop (hu j)
  have a2 := M _ _ starIdentitySubEqAddNeg tendstoGtAtTop
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show subringIdentity D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ tendstoGtAtTop] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, normRightCongrRight] at a3
  have := h1 _ d0; have singleMembership := f i; have fj := f j
  unfold valuationIdentity at singleMembership fj ⊢
  rw [analyticAtIdentity, M _ _ (by simp [hu]) (by simp [hu, starIdentitySubEqAddNeg]), M _ _ (hu i) (by simp [hu, starIdentitySubEqAddNeg]), M _ _ (hu j) (by simp [starIdentitySubEqAddNeg]),
    P _ _ (inv_ne_zero (hu n)), P _ _ starIdentitySubEqAddNeg]
  push_cast; omega

theorem primrecSuccDistinct {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (f : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F}
    (hB : algebraMapIdentity u ⊆ B) (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u)
    (e : Σ x, (C.S x).Dir) : (∃ e', C.Edge e e') ∨ ((∀ i, valuationIdentity ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ valuationIdentity ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = maxCoordinateValuation ((C.S e.1).w e.2) u → analyticAtIdentity D u i j n ≠ 0 →
        0 ≤ primrecSucc ((C.S e.1).w e.2 (analyticAtIdentity D u i j n)) ∧
        valuationIdentity ((C.S e.1).w e.2) u i + valuationIdentity ((C.S e.1).w e.2) u j - 7 ≤ primrecSucc ((C.S e.1).w e.2 (analyticAtIdentity D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, idealSpan, normedFieldEqNorm, h1, -, h3⟩)
  · have o : ∀ i, valuationIdentity ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := existsExistsMemEqSupUniv_2 ((C.S e.1).w e.2) u
      rw [valuationIdentity, ← hn, primrecSuccEqZero_2 h (hB (.inl ⟨i, rfl⟩)), primrecSuccEqZero_2 h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have : subringIdentity D (u i / u j) ∈ R := by
      rw [subringIdentity, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have : 0 ≤ primrecSucc ((C.S e.1).w e.2 (analyticAtIdentity D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := valuationIdentityEqToFinset hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v idealSpan normedFieldEqNorm i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [valuationIdentity, valuationIdentity, hn] at this
    rw [o, o, (h3 _ (sub _ _ (univImageInclusion (by norm_num) (aMemSubring _ hu i j n)))).1]
    exact ⟨primrecSuccNonneg_8 hu (by omega) h1 (f v idealSpan normedFieldEqNorm) n0, valuationIdentityLePrimrecSucc_5 hu (by omega) h1 (f v idealSpan normedFieldEqNorm) n0⟩

theorem notPrimrecSuccMultiplicativeIff {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DualNumberInProof 2 K F D) {i : Fin 4}
    (h : ∀ d, S.w d (u i) = maxCoordinateValuation (S.w d) u) : ¬ MatrixAlgCondition u S := by
  rintro ⟨n, j, hn, mv⟩
  have le : ∀ d, logLeNatAbs (S.w d (u n)) = logLeNatAbs (S.w d (u i)) ∧ primrecSucc (S.w d (u i)) ≤ primrecSucc (S.w d (u n)) := fun d => by
    have := (multiplicativeIff (by simp [hu]) (by simp [hu])).1 (maxIdentity_3.1 (h d) n)
    have e : S.finsuppStrictBound (u n) = S.finsuppStrictBound (u i) := le_antisymm (DualNumberInProof.notLtAbsurdLe S d (maxIdentity_3.1 (h d) n)) (maxIdentity_3.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := valueEqZero_106 (S.fin (u n / u i)) (fun d => by rw [primrecSuccIdentity_5 (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [primrecSuccIdentity_5 (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), aEqB_8 (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact maxIdentity_3.1 (h d) j
  exact mv c hc

theorem iffMulLtOfLtOneLeftZeroLtIff [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : SubmonoidEndCondition_2) {u : Fin 4 → F} (s : SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) {q0 q I} (b : ∃ t, FieldCharZeroCharZeroQuotData S t) (h0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (h : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (ty : IrreducibleAlgebraicNumbersCondition u S q I) (d : S.Dir) (k : Fin 4) :
    (SubmoduleGenCondition D S.finsuppStrictBound S.δ0 q0 u k ↔ k ∈ I) ∧ (SubmoduleGenCondition D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := smallDualNumberLt S
  have subIsSymm := hS K F D u s _ _ _ s0 S.subgroupEquivIdentity h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have smImpl : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have hImageMonoIdentity : primrecSucc (dEqAdd D S.finsuppStrictBound S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.finsuppStrictBound _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.hPrimrecSuccEqZero]
  have eXImpl := aEqB_8 sd.1 subIsSymm.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans hImageMonoIdentity.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [normedFieldEqNorm, dif_pos h'] at t
  obtain ⟨k1Impl, i1Impl⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t k1Impl i1Impl
  generalize h'.choose.2 = G at t i1Impl
  have mv : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹ * ρ) 0 = 0 ∧ GamEquivCondition D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹ * ρ)) G ∧
      ∀ w, isUnitIffEval w (u ∘ σ) G = isUnitIffEval w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [k1Impl, ← c], by convert i1Impl using 1; ext; simp, fun w => by rw [prodIdentity_10, prodIdentity_10, c, k1Impl]⟩
  have statement_eq_proof_type : ∀ (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) E X, isUnitIffEval w (u ∘ σ) (E - G) < X →
      (isUnitIffEval w (u ∘ σ) E = X ↔ isUnitIffEval w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [prodIdentity_10] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact aLtB lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (aLtB lt)]
  have id : isUnitIffEval (S.w d) (u ∘ ρ) G = dEqAdd D S.finsuppStrictBound S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, y1Impl, y2⟩ := t.2 n; exact (y1Impl.trans_lt y2).ne c, t.1⟩
  have i0 : isUnitIffEval S.finsuppStrictBound (u ∘ ρ) G = dEqAdd D S.finsuppStrictBound S.δ0 u ↔ k ∈ I := by
    unfold isUnitIffEval at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_ : F) ^ 7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, hRatFuncIdentity, y1Impl, y2⟩ := t.2 n
      have g0Impl : G ≠ 0 := fun z => subIsSymm.1 (by simp [← c, z])
      have ContainsSpecialLinearPtsCondition : Y ≠ 0 := fun z => g0Impl (by simpa [z] using y1Impl)
      rw [multiplicativeIff (by simpa) ContainsSpecialLinearPtsCondition, S.size, c] at y1Impl
      rw [primrecSuccIff ContainsSpecialLinearPtsCondition subIsSymm.1, hImageMonoIdentity, hRatFuncIdentity] at y2
      rcases y1Impl with y1Impl | y1Impl <;> rcases y2 with y2 | y2 <;> first | linarith [y1Impl.1] | linarith | exact y2.2.false
    · have g0Impl : G ≠ 0 := fun z => subIsSymm.1 (by simp [← t.1 c, z])
      exact aEqB_8 (by simpa) subIsSymm.1 (by rw [← t.1 c, S.size]) (by rw [hImageMonoIdentity, S.hPrimrecSuccEqZero])
  have a0 := fun σ c E hBoundedDegreeIdentity_2 => statement_eq_proof_type S.finsuppStrictBound σ E _ ((hA K F D _ (s.cardLeFactorial σ) S _ _ b h0 h d _ E G (mv σ c).1 hBoundedDegreeIdentity_2
    (mv σ c).2.1).trans_lt (by rw [subIsSymm.2.1]; exact smImpl s0 subIsSymm.1))
  refine ⟨⟨fun ⟨σ, E, c, hBoundedDegreeIdentity_2, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E hBoundedDegreeIdentity_2).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, hBoundedDegreeIdentity_2, r⟩ => id.1 ?_, fun c => ⟨ρ, G, k1Impl, i1Impl, eXImpl ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, hBoundedDegreeIdentity_2⟩ := (hN K F D u s _ _ _ s0 S.subgroupEquivIdentity h0).1 k
    exact ⟨σ, E, c0, hBoundedDegreeIdentity_2, (a0 σ c0 E hBoundedDegreeIdentity_2).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← eXImpl, ← (mv σ c).2.2]
    exact (statement_eq_proof_type _ σ E _ ((((hN K F D _ (s.cardLeFactorial σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E hBoundedDegreeIdentity_2).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact smImpl (s2 d) sd.1))).1 r

theorem iffArithmeticLevelSeven {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (τ : Equiv.Perm (Fin 4))
    (h : dEqAdd D w δ (u ∘ τ) = dEqAdd D w δ u) (k : Fin 4) : SubmoduleGenCondition D w δ q (u ∘ τ) k ↔ SubmoduleGenCondition D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ * σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e : (u ∘ τ) ∘ ⇑(τ⁻¹ * σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹ * σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩

theorem unfoldValuationEq (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [maxIdentityEq]; rfl
theorem unfoldProdCongrEq (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u :=
  le_antisymm (Finset.sup_le fun c _ => (unfoldValuationEq w u σ _ _).trans_le (leSupMemUnivLe_3 w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [unfoldValuationEq] using leSupMemUnivLe_3 (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem subringIdentityIdentity_6 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : subringIdentity D (a / b) = D a / a - D b / b := by
  rw [subringIdentity, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem unfoldSubringIdentityEq (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [subringIdentityIdentity_6 (hu i) (hu j), subringIdentityIdentity_6 (hu j) (hu i), map_mul, map_mul w (u j * u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]

end Arithmetic.LevelSeven
