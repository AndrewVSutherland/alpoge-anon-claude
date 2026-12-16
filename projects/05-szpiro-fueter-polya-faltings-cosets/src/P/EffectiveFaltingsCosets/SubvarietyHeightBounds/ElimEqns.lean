module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.EqnsIsHomogeneousX
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.FinsuppMembership
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Restrict
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.CorollariesLogCotangent
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open NumberField MvPolynomial CorollariesLogCotangentCondition_9

section Sized
variable {k : Type} [Field k] {n : ℕ} {θ : k}

private theorem sizedInProof {a b : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized a θ p) (hab : a ≤ b) :
    Sized b θ p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, (Arithmetic.V.EffectiveForm.boundedDegree_2 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a b q q).1 hab hq, rfl⟩

private theorem sizedMvPolynomial_2 (θ : k) (j : Fin (n + 1)) : Sized 1 θ (X j : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, -, hX, -⟩ := Arithmetic.V.EffectiveForm.boundedDegree_2 (Option (Fin (n + 1))) (Option (Fin (n + 1))) 1 1 0 0
  exact ⟨X (some j), hX _, by simp [GeneratedCotangent.specialise]⟩

private theorem sizedMvPolynomial (a : ℕ) : Sized a θ (0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, h0, -⟩ := Arithmetic.V.EffectiveForm.boundedDegree_2 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a a 0 0
  exact ⟨0, h0, by simp [GeneratedCotangent.specialise]⟩

private theorem sizedInProof_3 {a b : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized a θ p) (h' : Sized b θ p') :
    Sized (a + b) θ (p * p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := Arithmetic.V.EffectiveForm.boundedDegree_2 _ (Option (Fin (n + 1))) a b q q'
  exact ⟨q * q', hm hq hq', by simp [GeneratedCotangent.specialise]⟩

private theorem sizedInProof_12 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized a θ p) (e : ℕ) :
    Sized (e * a) θ (p ^ e) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := Arithmetic.V.EffectiveForm.boundedDegree_2 _ (Option (Fin (n + 1))) a a q q
  exact ⟨q ^ e, hp hq e, by simp [GeneratedCotangent.specialise]⟩

private theorem sizedInProof_17 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized a θ p) : Sized a θ (-p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := Arithmetic.V.EffectiveForm.boundedDegree_2 _ (Option (Fin (n + 1))) a a q q
  exact ⟨-q, hn hq, by simp [GeneratedCotangent.specialise]⟩

private theorem sizedInProof_13 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized a θ p) (h' : Sized a θ p') :
    Sized (a + 1) θ (p + p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, ha, -⟩ := Arithmetic.V.EffectiveForm.boundedDegree_2 _ (Option (Fin (n + 1))) a a q q'
  exact ⟨q + q', ha hq hq', by simp [GeneratedCotangent.specialise]⟩

private theorem sizedInProof_6 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized a θ p) (h' : Sized a θ p') :
    Sized (a + 1) θ (p - p') := by
  rw [sub_eq_add_neg]
  exact sizedInProof_13 h (sizedInProof_17 h')

private theorem sizedMembership {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized a θ (f i)) : Sized (a + Fintype.card β) θ (∑ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    Arithmetic.V.EffectiveForm.boundedDegree_2 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∑ i, q i, (hs Finset.univ q fun i _ => hq i).1, ?_⟩
  simp only [GeneratedCotangent.specialise] at hqs ⊢
  simp [hqs]

private theorem sizedMembership_2 {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized a θ (f i)) : Sized (Fintype.card β * a) θ (∏ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    Arithmetic.V.EffectiveForm.boundedDegree_2 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∏ i, q i, (hs Finset.univ q fun i _ => hq i).2, ?_⟩
  simp only [GeneratedCotangent.specialise] at hqs ⊢
  simp [hqs]

private theorem generatedCotangentEqRename {m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (q : MvPolynomial (Option (Fin (n + 1))) ℤ) :
    GeneratedCotangent.specialise θ (rename (Option.map f) q) = rename f (GeneratedCotangent.specialise θ q) := by
  simp only [GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => rcases o with _ | j <;> simp [hp]

private theorem sizedMvPolynomial_3 {m a : ℕ} (f : Fin (n + 1) → Fin (m + 1)) {p : MvPolynomial (Fin (n + 1)) k}
    (h : Sized a θ p) : Sized a θ (rename f p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -⟩ :=
    Arithmetic.V.EffectiveForm.boundedDegree_2 (Option (Fin (n + 1))) (Option (Fin (m + 1))) a a q q
  exact ⟨rename (Option.map f) q, hr hq _, generatedCotangentEqRename f q⟩

end Sized

private theorem addLeTotalDegree {r g : ℕ} {F : Type} [CommSemiring F] {p : MvPolynomial (Fin (r + 1)) F}
    (hp : p.totalDegree ≤ g) {α : Fin (r + 1) →₀ ℕ} (hα : α ∈ p.support) (m : Fin (r + 1)) : α m ≤ g := by
  refine le_trans ?_ ((le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem supportLeTotalDegree {r g : ℕ} {F : Type} [CommSemiring F] (p : MvPolynomial (Fin (r + 1)) F)
    (hp : p.totalDegree ≤ g) : p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ m, α m ≤ g := fun α hα m => addLeTotalDegree hp hα m
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α m => ⟨min (α m) g, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext m
        have := congrFun hab m
        simp only [Fin.mk.injEq, min_eq_left (hle a ha m), min_eq_left (hle b hb m)] at this
        exact this
    _ = (g + 1) ^ (r + 1) := by simp

variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

private theorem cardLePow_69 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hr : r + 1 ≤ g) (hdegImpl : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (ArithmeticHyperbolicCarrier σ) ≤ g * (g + 1) ^ g := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)
      ≤ ∑ _i : ι', (g + 1) ^ g := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact (Finset.card_filter_le _ _).trans ((supportLeTotalDegree _ (hdegImpl i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hr))
    _ ≤ g * (g + 1) ^ g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

private theorem existsRangeAlgebraicIndependent {g T : ℕ} (hg : 1 ≤ g) (hT : T ≤ g * (g + 1) ^ g) :
    ∃ Q, g ≤ Q ∧ T ≤ Q ∧ (g + 1) ^ g ≤ Q ∧ 1 ≤ Q ∧ 34 * Q ^ 4 ≤ corollariesLogCotangent g := by
  have hP : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨(g + 2) ^ (g + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact Nat.one_le_pow _ _ (by omega)
  · have ltTransPolynomialIdentityLt : 34 ≤ (g + 2) ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 12)
    have : corollariesLogCotangent g = (g + 2) ^ 12 * ((g + 2) ^ (g + 1)) ^ 4 := by
      unfold corollariesLogCotangent; rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_right _ ltTransPolynomialIdentityLt

theorem cardBound_33 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g) (hr : r + 1 ≤ g)
    (hdegImpl : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (ArithmeticHyperbolicCarrier σ) ≤ corollariesLogCotangent g := by
  obtain ⟨Q, -, hT, -, hQ, h⟩ := existsRangeAlgebraicIndependent (by omega) (cardLePow_69 hcard hr hdegImpl)
  nlinarith [Nat.one_le_pow 4 Q hQ, pow_le_pow_left₀ (Nat.zero_le _) hQ 3]

theorem elimEqns [NumberField k] {g : ℕ} {θ : k} [Fintype ι] {ω : LogForms ρ} (h : IntermediateFieldAdjoinCondition_2 g θ ρ ω)
    {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hdegImpl : ∀ i, (σ i).totalDegree ≤ g) :
    IntermediateFieldAdjoinCondition_2 (corollariesLogCotangent g) θ (Sum.elim (eqns ρ) (finsuppMembership k σ)) (restrictImpl (eqnsInProof (ArithmeticHyperbolicCarrier σ) ω) (finsuppMembership k σ)) := by
  obtain ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, hι, hr, hM, hg, hρ, hc⟩ := h
  obtain ⟨Q, hgQImpl, hLogLePow_16, hPQ, hQ1Impl, hQ⟩ := existsRangeAlgebraicIndependent (by omega) (cardLePow_69 hcard hr hdegImpl)
  have hAddBound_19 : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ hQ1Impl
  have hMapSubLeIdentity : Q * Q ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q * Q * (Q * Q) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hQ1Impl hQ1Impl)
  have hSized_2 : 34 ≤ corollariesLogCotangent g := by linarith only [hQ, hMapSubLeIdentity, hAddBound_19, hQ1Impl]
  have constantHImpl : g ≤ corollariesLogCotangent g := by linarith only [hQ, hMapSubLeIdentity, hAddBound_19, hgQImpl]
  have hN : (r + 1) * (Fintype.card (ArithmeticHyperbolicCarrier σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨h1, ⟨μ, hμ, (Arithmetic.V.EffectiveForm.boundedDegree_2 Unit Unit g _ μ μ).1 constantHImpl arithmeticEffectiveForm_60, hHbasis_15⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hNN := Nat.mul_le_mul hN hN
    have h2 : Fintype.card ι * (Fintype.card (ArithmeticHyperbolicCarrier σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (r + 1) * (Fintype.card (ArithmeticHyperbolicCarrier σ) * 3) ≤ Q * (3 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (r + 1) * Fintype.card ι' ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    linarith only [hNN, h2, h3, h4, hMapSubLeIdentity, hQ]
  · rw [dim, Nat.sub_add_cancel Fintype.card_pos]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hN, hMapSubLeIdentity, hQ]
  · show ω.M + 1 ≤ corollariesLogCotangent g
    omega
  · show ω.g + Fintype.card (ArithmeticHyperbolicCarrier σ × Fin 2) ≤ corollariesLogCotangent g
    rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [hg, hgQImpl, hLogLePow_16, hAddBound_19, hMapSubLeIdentity, hQ]
  · rintro ((⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩) | p)
    · exact sizedInProof (sizedInProof_6 (sizedInProof_3 (sizedMvPolynomial_2 θ _) (sizedMvPolynomial_2 θ _)) (sizedInProof_3 (sizedMvPolynomial_2 θ _) (sizedMvPolynomial_2 θ _)))
        (by omega)
    · exact sizedInProof (sizedMvPolynomial_3 _ (hρ i)) constantHImpl
    · refine sizedInProof (?_ : Sized 3 θ (hNeBoundedDegree (k := k) l s t)) (by omega)
      fin_cases t
      · show Sized 3 θ (Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact sizedInProof_6 (sizedInProof_3 (sizedMvPolynomial_2 θ _) (sizedMvPolynomial_2 θ _)) (sizedInProof (sizedInProof_12 (sizedMvPolynomial_2 θ _) 2) (by norm_num))
      · show Sized 3 θ (Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none) : MvPolynomial _ k)
        exact sizedInProof_6 (sizedInProof_13 (sizedMvPolynomial_2 θ _) (sizedMvPolynomial_2 θ _)) (sizedInProof (sizedMvPolynomial_2 θ _) (by norm_num))
      · show Sized 3 θ (Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact sizedInProof_6 (sizedInProof_3 (sizedMvPolynomial_2 θ _) (sizedMvPolynomial_2 θ _)) (sizedInProof (sizedInProof_12 (sizedMvPolynomial_2 θ _) 2) (by norm_num))
    · show Sized _ θ (finsuppMembership k σ p)
      rw [finsuppMembership, ← Finset.sum_coe_sort]
      refine sizedInProof (sizedMembership fun α => sizedInProof_3 (sizedMvPolynomial_2 θ _)
        (sizedMembership_2 fun m => sizedInProof (b := g) (sizedInProof_12 (sizedMvPolynomial_2 θ _) _) ?_)) ?_
      · rw [mul_one]
        exact addLeTotalDegree (hdegImpl p.2) α.2 m
      · rw [Fintype.card_coe, Fintype.card_fin]
        have hs := supportLeTotalDegree (σ p.2) (hdegImpl p.2)
        have hs' : (g + 1) ^ (r + 1) ≤ Q := (Nat.pow_le_pow_right (by omega) hr).trans hPQ
        have hrgImpl : (r + 1) * g ≤ Q * Q := Nat.mul_le_mul (by omega) hgQImpl
        linarith only [hs, hs', hrgImpl, hAddBound_19, hMapSubLeIdentity, hQ, hQ1Impl]
  · intro a j j'
    show Sized _ θ (coeff (S := ArithmeticHyperbolicCarrier σ) ω a j j')
    unfold coeff
    split
    · unfold mvPolynomialDim_3
      split_ifs
      · exact sizedInProof (sizedInProof_3 (sizedMvPolynomial_2 θ _) (sizedMvPolynomial_3 _ (hc _ _ _))) (by omega)
      · exact sizedMvPolynomial _
    · unfold mvPolynomialDim_2
      split_ifs
      · exact sizedInProof (sizedInProof_17 (sizedInProof_12 (sizedMvPolynomial_2 θ _) _)) (by omega)
      · exact sizedInProof (sizedInProof_3 (sizedInProof_12 (sizedMvPolynomial_2 θ _) _) (sizedMvPolynomial_2 θ _)) (by omega)
      · exact sizedInProof (sizedInProof_12 (sizedMvPolynomial_2 θ _) _) (by omega)
      · exact sizedMvPolynomial _

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
