import P.BombieriLangHeights.SearchProcedures.IsAdmissible

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial NumberField V.SchemeSetting V.EffectiveForm Computable

namespace RothConditionUniformCondition

def polynomialIdentity_2 (G : ℕ → ℕ) (a t : ℕ) : ℕ := a * a + a + 1 + (G t + t)

def subMembership (G : ℕ → ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => polynomialIdentity_2 G (subMembership G L k) (L.getD k 0)

lemma sLeStep (G : ℕ → ℕ) (a t : ℕ) : a ≤ polynomialIdentity_2 G a t ∧ a * a + a + 1 ≤ polynomialIdentity_2 G a t ∧ G t + t ≤ polynomialIdentity_2 G a t := by
  unfold polynomialIdentity_2; generalize a * a = p; generalize G t = q; omega

lemma supportedBound (G : ℕ → ℕ) (L : List ℕ) : Monotone (subMembership G L) :=
  monotone_nat_of_le_succ fun _ => (sLeStep G _ _).1

lemma getDLeSubMembership (G : ℕ → ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ≤ subMembership G L (k + 1) := by
  have := (sLeStep G (subMembership G L k) (L.getD k 0)).2.2
  simp only [subMembership]; omega

lemma subMembershipIdentity_35 (G : ℕ → ℕ) (L M : List ℕ) : ∀ k ≤ L.length, subMembership G (L ++ M) k = subMembership G L k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [subMembership]
    rw [subMembershipIdentity_35 G L M k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

lemma computableGtGetD_2 {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) 0 :=
  (option_getD (list_getElem?.comp hf hg) (const 0)).of_eq fun a => by simp [List.getD_eq_getElem?_getD]

lemma computableInProof_127 : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp

lemma computableGtMul_5 : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp

lemma computablePolynomialIdentity {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (polynomialIdentity_2 G) :=
  computableInProof_127.comp (computableInProof_127.comp (computableInProof_127.comp (computableGtMul_5.comp fst fst) fst) (const 1))
    (computableInProof_127.comp (hG.comp snd) snd)

lemma computableSubMembership {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (subMembership G) := by
  refine (nat_rec snd (const 2) (h := fun p q => polynomialIdentity_2 G q.2 (p.1.getD q.1 0))
    ((computablePolynomialIdentity hG).comp (snd.comp snd) (computableGtGetD_2 (fst.comp fst) (fst.comp snd)))).of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => polynomialIdentity_2 G a (L.getD k 0)) ih

lemma getDInProof (hB : MvPolynomialBoundedDegreeCondition) {s s' : ℕ} {T : List ℕ} {x : ℕ → ℂ} (h : s ≤ s') (hr : SubringMulVecCondition s T x) :
    SubringMulVecCondition s' T x := by
  obtain ⟨H, h0, hb, hz⟩ := hr
  exact ⟨H, h0, (hB _ Unit s s' H 0).1 h hb, hz⟩

lemma lowBound_3 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) {N : ℕ} {x : ℕ → ℂ} (hl : SubmoduleCondition c N x) : SubmoduleCondition c' N x := by
  intro F _ _ i y hy
  refine (hl F i y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) ?_)
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h1
  linarith

lemma existsNeMapEqOfCardLtGet (hB : MvPolynomialBoundedDegreeCondition) (N : ℕ) (x : ℕ → ℂ) : InrInlCarrier 2 N (N + 1) x := by
  intro T hT hlt
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin T.length => (⟨T.get l, hlt _ (List.get_mem _ _)⟩ : Fin N)) (by simp [hT])
  have heImpl : T.get i = T.get j := congrArg Fin.val he
  have hX := (hB (Fin T.length) Unit 1 1 0 0).2.2.1
  refine ⟨X i - X j, sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hij), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hB (Fin T.length) Unit 1 1 (X i) (-X j)).2.2.2.2.2.1 (hX i) ((hB _ Unit 1 1 (X j) 0).2.2.2.2.1 (hX j))
  · simp only [map_sub, aeval_X, heImpl, sub_self]

lemma finrankEqWithTop {γ : Type} (S : List γ) (R : γ → ℕ → Prop) (h : ∀ g ∈ S, ∃ s₀, ∀ s, s₀ ≤ s → R g s) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ g ∈ S, R g s := by
  induction S with
  | nil => exact ⟨0, fun _ _ g hg => by simp at hg⟩
  | cons a S ih =>
    obtain ⟨s₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨s₂, h₂⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨max s₁ s₂, fun s hs g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h₁ s (le_of_max_le_left hs)
    · exact h₂ s (le_of_max_le_right hs) g hg

end RothConditionUniformCondition

open RothConditionUniformCondition in
theorem hpieceFlatMap : RothConditionUniformCondition := by
  rintro ⟨G, hCoeffMemSubring, monicInProof_33, hG⟩ hB hE ⟨l, hl, hsep⟩ hCoeffMemL ⟨PpImpl, hPp, hpiece⟩
  obtain ⟨valueEqZero_11, hFlatMap, hImageEqBy_2⟩ := hE.flatMapInProof (β := ℕ)
  have hsub : Computable₂ (· - · : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hlev := computableSubMembership hCoeffMemSubring
  refine ⟨fun s d => d * G (s + d) + d * (s * (s + 1)), ?_, fun z => ∃ L : List ℕ,
    z.1.1 + subMembership G L z.1.1 ≤ z.2 ∧ ∀ k < z.1.1, ∀ T ∈ valueEqZero_11 (List.range z.1.1, z.1.1 - k),
      ∀ Q ∈ l ((z.1.1, z.1.1 - k), subMembership G L k), PpImpl (((z.1.1, z.1.2), T, Q), L.getD k 0), ?_, ?_⟩
  · exact computableInProof_127.comp (computableGtMul_5.comp snd (hCoeffMemSubring.comp (computableInProof_127.comp fst snd)))
      (computableGtMul_5.comp snd (computableGtMul_5.comp fst (computableInProof_127.comp fst (const 1))))
  · have h5 := hE.comp hPp (f := fun y : ((((((ℕ × List SearchProcedure) × ℕ) × List ℕ) × ℕ) × List ℕ) × List SearchProcedure) =>
        (((y.1.1.1.1.1.1, y.1.1.1.1.1.2), y.1.2, y.2), y.1.1.1.2.getD y.1.1.2 0))
      (pair (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (pair (snd.comp fst) snd)) (computableGtGetD_2 (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
    have h4 := hE.all h5 (l := fun u : ((((ℕ × List SearchProcedure) × ℕ) × List ℕ) × ℕ) × List ℕ =>
        l ((u.1.1.1.1.1, u.1.1.1.1.1 - u.1.2), subMembership G u.1.1.2 u.1.2))
      (hl.comp (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
        (hlev.comp (snd.comp (fst.comp fst)) (snd.comp fst))))
    have h3 := hE.all h4 (l := fun v : (((ℕ × List SearchProcedure) × ℕ) × List ℕ) × ℕ =>
        valueEqZero_11 (List.range v.1.1.1.1, v.1.1.1.1 - v.2))
      (hFlatMap.comp (pair (Primrec.list_range.to_comp.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp fst))) snd)))
    have h2 := hE.rEPredComputable h3 (n := fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ => w.1.1.1) (fst.comp (fst.comp fst))
    obtain ⟨_, hle⟩ := Primrec.nat_le
    have hA : Computable fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ => w.1.1.1 + subMembership G w.2 w.1.1.1 :=
      computableInProof_127.comp (fst.comp (fst.comp fst)) (hlev.comp snd (fst.comp (fst.comp fst)))
    have hdec : Computable fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ => decide (w.1.1.1 + subMembership G w.2 w.1.1.1 ≤ w.1.2) :=
      (hle.to_comp.comp (hA.pair (snd.comp fst))).of_eq fun _ => decide_eq_decide.2 Iff.rfl
    have h1 := hE.and (ComputablePred.to_re (p := fun w : ((ℕ × List SearchProcedure) × ℕ) × List ℕ =>
        w.1.1.1 + subMembership G w.2 w.1.1.1 ≤ w.1.2) ⟨inferInstance, hdec⟩) h2
    exact hE.ex h1
  intro N E
  constructor
  · rintro s ⟨L, hbdImpl, hgood⟩ x hx
    dsimp only at hbdImpl hgood
    by_contra hlowImpl
    have hSubMembershipEqSupportedBound : ∀ k ≤ N, subMembership G L k ≤ s := fun k hk => (supportedBound G L hk).trans (by omega)
    have key : ∀ k ≤ N, InrInlCarrier (subMembership G L k) N (N - k + 1) x := by
      intro k
      induction k with
      | zero => intro _; simpa [subMembership] using existsNeMapEqOfCardLtGet hB N x
      | succ k ih =>
        intro hk T hT hadmImpl
        have ncardInProof_5 : T.length = N - k := by omega
        have hDepPos_3 := ih (by omega)
        rw [show N - k + 1 = T.length + 1 by omega] at hDepPos_3
        have hstepImpl := sLeStep G (subMembership G L k) (L.getD k 0)
        rcases hsep _ N T x hadmImpl hDepPos_3 with hr | ⟨hnd, Q, hQ, hroots⟩
        · exact getDInProof hB hstepImpl.2.1 hr
        · rw [ncardInProof_5] at hQ
          have hp := hgood k (by omega) T ((hImageEqBy_2 _ _ _).2 ⟨ncardInProof_5, fun i hi => List.mem_range.2 (hadmImpl i hi)⟩) Q hQ
          rcases (hpiece N E T Q hadmImpl).1 _ hp G hG hnd x hx hroots with hr | hl'
          · exact getDInProof hB hstepImpl.2.2 hr
          · refine absurd (lowBound_3 (fun d => ?_) hl') hlowImpl
            have ht : L.getD k 0 ≤ s := (getDLeSubMembership G L k).trans (hSubMembershipEqSupportedBound _ hk)
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_left d (monicInProof_33 (by omega)))
    have halImpl := hCoeffMemL _ N x (by simpa using key N le_rfl)
    refine hlowImpl (lowBound_3 (fun d => ?_) halImpl)
    have h1 := hSubMembershipEqSupportedBound N le_rfl
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
  · intro hgen
    have build : ∀ m ≤ N, ∃ L : List ℕ, L.length = m ∧ ∀ k < m, ∀ T ∈ valueEqZero_11 (List.range N, N - k),
        ∀ Q ∈ l ((N, N - k), subMembership G L k), PpImpl (((N, E), T, Q), L.getD k 0) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨L, hLLeLam, hL⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := finrankEqWithTop (valueEqZero_11 (List.range N, N - m))
          (fun T s => ∀ Q ∈ l ((N, N - m), subMembership G L m), PpImpl (((N, E), T, Q), s)) fun T hT =>
            finrankEqWithTop _ (fun Q s => PpImpl (((N, E), T, Q), s)) fun Q _ =>
              (hpiece N E T Q fun i hi => List.mem_range.1 (((hImageEqBy_2 _ _ _).1 hT).2 i hi)).2
                (List.ne_nil_of_length_pos (by rw [((hImageEqBy_2 _ _ _).1 hT).1]; omega)) hgen
        refine ⟨L ++ [t], by simp [hLLeLam], fun k hk => ?_⟩
        rw [subMembershipIdentity_35 G L [t] k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hL k hk
        · subst hk
          have : (L ++ [t]).getD k 0 = t := by rw [← hLLeLam]; simp
          rw [this]; exact ht t le_rfl
    obtain ⟨L, -, hL⟩ := build N le_rfl
    exact ⟨N + subMembership G L N, L, le_rfl, hL⟩

end Arithmetic.SearchHeights
