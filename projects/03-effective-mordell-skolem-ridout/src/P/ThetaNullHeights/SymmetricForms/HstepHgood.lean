module
public import P.ThetaNullHeights.SymmetricForms.Below
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.ModelProximityRelations.AevalEqRange
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm

section PairFilterLogUpdateCommData
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem boundedDegree (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 h hP

private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

private theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegree_4 (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem boundedDegreeMvPolynomial_5 (hP : Bounded g P) (i : σ) : Bounded (2 * g) (pderiv i P) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 hP i

private theorem boundedDegreeRename (f : σ → τ) (hP : Bounded g P) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegreeMembership_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem foldrLeBoundedDegree (hP : Bounded g P) (ℓ : List σ) :
    Bounded (2 ^ ℓ.length * g) (ℓ.foldr (fun i R => pderiv i R) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    have := boundedDegreeMvPolynomial_5 ih i
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this

end PairFilterLogUpdateCommData

section OneVariable
variable {θ η : Type} [DecidableEq θ] [DecidableEq η]

private theorem pderivEqZero_4 (y : η) (c : MvPolynomial θ ℤ) :
    pderiv (Sum.inr y) (rename (Sum.inl : θ → θ ⊕ η) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X]

private theorem pderivEqPolynomial_8 (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (Polynomial.derivative p).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rcases n with _ | n
    · simp [pderivEqZero_4]
    · simp [Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, pderivEqZero_4,
        pderiv_X]
      ring

private theorem pderivEqZero_28 {y y' : η} (h : y' ≠ y) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y') (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderivEqZero_4, pderiv_X, Pi.single_apply, h]

private theorem aevalIdentity_828 {F : Type} [CommRing F] (x : θ ⊕ η → F) (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    aeval x (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (p.map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c => simp [aeval_rename]

private theorem boundedDegreeEval_2 {s : ℕ} (y : η) {p : Polynomial (MvPolynomial θ ℤ)} (hp : NatDegreeBoundedDegreeCondition s p) :
    Bounded (3 * s + 1) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine boundedDegree ?_ (boundedDegreeMembership_2 _ _ fun i hi => boundedDegree (g := s + i * 1) (g' := 2 * s) ?_
    (boundedDegree_3 (boundedDegreeRename Sum.inl (hp.2 i)) (boundedDegree_4 (boundedDegreeMvPolynomial _) i)))
  · rw [Finset.card_range]; have := hp.1; omega
  · have := Finset.mem_range.mp hi; have := hp.1; omega

end OneVariable

private theorem polynomialIdentity_123 {F : Type} [Field F] [CharZero F] (z : F) :
    ∀ p : Polynomial F, p ≠ 0 → p.eval z = 0 → ∃ k < p.natDegree,
      (Polynomial.derivative^[k] p).eval z = 0 ∧ (Polynomial.derivative^[k + 1] p).eval z ≠ 0 := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp hz
    have hdegImpl : p.natDegree ≠ 0 := by
      intro h
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hz
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hz, map_zero])
    by_cases h0 : (Polynomial.derivative p).eval z = 0
    · have hNeInProof : Polynomial.derivative p ≠ 0 :=
        fun h => hdegImpl (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (Polynomial.derivative p).natDegree < d := hd ▸ Polynomial.natDegree_derivative_lt hdegImpl
      obtain ⟨k, hk, h1, h2⟩ := ih _ hlt _ rfl hNeInProof h0
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply],
        by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, Nat.pos_of_ne_zero hdegImpl, hz, h0⟩

private theorem mvPolynomialGtIsLeft {θ η F : Type} [Fintype θ] [Fintype η] [DecidableEq θ] [DecidableEq η]
    [Field F] [CharZero F] (I : Ideal (MvPolynomial (θ ⊕ η) ℤ)) (s : ℕ)
    (hI : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧ NatDegreeBoundedDegreeCondition s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I)
    (x : θ ⊕ η → F) (hx : ∀ G ∈ I, aeval x G = 0) :
    ∃ ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ, (∀ i, Bounded (2 ^ s * (3 * s + 1)) (ρ i)) ∧
      AevalPderivCondition (Finset.univ.filter fun t => t.isLeft) ρ x := by
  choose q hmonImpl hq evalRenameInProof using hI
  have root : ∀ y, ∃ k ≤ s, aeval x ((Polynomial.derivative^[k] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 ∧
      aeval x ((Polynomial.derivative^[k + 1] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) ≠ 0 := by
    intro y
    have hz : ((q y).map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) = 0 := by
      rw [← aevalIdentity_828]; exact hx _ (evalRenameInProof y)
    obtain ⟨k, hk, h0, h1⟩ := polynomialIdentity_123 (x (Sum.inr y)) _ ((hmonImpl y).map _).ne_zero hz
    refine ⟨k, (hk.le.trans Polynomial.natDegree_map_le).trans (hq y).1, ?_, ?_⟩
    · rw [aevalIdentity_828, ← Polynomial.iterate_derivative_map]; exact h0
    · rw [aevalIdentity_828, ← Polynomial.iterate_derivative_map]; exact h1
  choose k mulIdentity_8 hk0Impl hk1Impl using root
  have hiterImpl : ∀ y j, (Polynomial.derivative^[j] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) =
      (pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
    intro y j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, pderivEqPolynomial_8]
  have hbound : ∀ y j, Bounded (2 ^ j * (3 * s + 1)) ((pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)))) := by
    intro y j
    induction j with
    | zero => simpa using boundedDegreeEval_2 y (hq y)
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      exact boundedDegreeMvPolynomial_5 ih _
  refine ⟨Sum.elim (fun _ => 0) fun y => (Polynomial.derivative^[k y] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)), ?_, ?_, ?_⟩
  · rintro (a | y)
    · exact (boundedDegree_2 (θ ⊕ η) (θ ⊕ η) (2 ^ s * (3 * s + 1)) 0 0 0).2.1
    · simp only [Sum.elim_inr]
      rw [hiterImpl]
      exact boundedDegree (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (mulIdentity_8 y))) (hbound y (k y))
  · rintro (a | y) hi
    · simp at hi
    · exact hk0Impl y
  · intro v hvImpl hsum
    funext i
    rcases i with a | y
    · exact hvImpl _ (by simp)
    · have h := hsum (Sum.inr y) (by simp)
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ => by rw [hvImpl (Sum.inl a) (by simp), zero_mul]),
        zero_add, Finset.sum_eq_single y (fun y' _ hy' => by
          simp only [Sum.elim_inr]; rw [pderivEqZero_28 hy', map_zero, mul_zero]) (by simp)] at h
      simp only [Sum.elim_inr] at h
      rw [pderivEqPolynomial_8, ← Function.iterate_succ_apply' Polynomial.derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (hk1Impl y)

private theorem aevalNeZero_36 {σ F : Type} [IsEmpty σ] [CommRing F] [CharZero F] (t : σ → F)
    {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval t H ≠ 0 := by
  have e : (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] F) = (Algebra.ofId ℤ F).comp (isEmptyAlgEquiv ℤ σ).toAlgHom :=
    MvPolynomial.algHom_ext fun i => isEmptyElim i
  intro h
  have h2 : algebraMap ℤ F (isEmptyAlgEquiv ℤ σ H) = 0 := (DFunLike.congr_fun e H).symm.trans h
  have h3 : isEmptyAlgEquiv ℤ σ H = 0 := (algebraMap ℤ F).injective_int (h2.trans (map_zero _).symm)
  exact hH ((isEmptyAlgEquiv ℤ σ).injective (h3.trans (map_zero _).symm))

private theorem sizeBound {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {G : ℕ → ℕ}
    (hG : ValuationCondition G) (x : ι → F) (left : ι → Prop) (Q : ℕ → Prop) (hQ : ∀ b b', b ≤ b' → Q b → Q b') (s : ℕ)
    (step : ∀ s', s ≤ s' → ∀ (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), (∀ t ∈ T, left t) →
      (∀ i, Bounded s' (ρ i)) → AevalPderivCondition T ρ x → Exceptional (G s') (fun t : T => x t) ∨ Q (G s')) :
    ∀ (k : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (b : ℕ), (∀ t ∈ T, left t) → T.card ≤ k → s ≤ b →
      (∀ i, Bounded b (ρ i)) → AevalPderivCondition T ρ x → Q (G ((G^[99])^[k] b)) := by
  intro k
  induction k with
  | zero =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, hH0, -, hH⟩ | hQb
    · obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      haveI : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
      exact absurd hH (aevalNeZero_36 _ hH0)
    · exact hQb
  | succ k ih =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, hH0, boundedDegree_138, hH⟩ | hQb
    · have hmapImpl : map (algebraMap ℤ F) H ≠ 0 := fun h =>
        hH0 (MvPolynomial.map_injective _ (algebraMap ℤ F).injective_int (h.trans (map_zero _).symm))
      obtain ⟨ℓ, j, hℓ, hx'⟩ := Arithmetic.V.EffectiveForm.PrimeCharPCondition.aevalEqRange ι ℤ F T ρ x H hx hmapImpl hH
      have hb' : b ≤ G^[99] b := hG.bLePow 99 b
      have hnew : Bounded (G^[99] b) (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H)) := by
        refine boundedDegreeRename _ (boundedDegree ?_ (foldrLeBoundedDegree boundedDegree_138 ℓ))
        have h1 : G b ≤ G^[1] b := le_rfl
        have h2 : 2 ^ ℓ.length ≤ G^[2] b :=
          (Nat.pow_le_pow_right two_pos (hℓ.trans boundedDegree_138.1)).trans (hG.powLeExp h1)
        exact (hG.mulLeMax h2 (hG.up h1 (by norm_num))).trans (hG.powLeSize (by norm_num) le_rfl)
      have := ih (T.erase j) _ (G^[99] b) (fun t ht => hl t (Finset.mem_of_mem_erase ht))
        (by rw [Finset.card_erase_of_mem j.2]; omega) (hb.trans hb')
        (fun i => by
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hnew
          · rw [Function.update_of_ne hij]; exact boundedDegree hb' (hρ i)) hx'
      rwa [Function.iterate_succ_apply]
    · refine hQ _ _ (hG.1 ?_) hQb
      rw [← Function.iterate_mul]
      exact hG.bLePow _ b

public theorem hstepHgood : PairConditionCondition := by
  intro G G' hJImpl hstepImpl s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ heightLeFinrank hframesInProof hbnImpl hcol hgood
  classical
  have hG := hJImpl.1
  have st := hstepImpl s g n b 𝒞 𝓗 L L' y x a₀ E₀ heightLeFinrank hframesInProof hbnImpl hcol hgood
  obtain ⟨ρ, hρ, hx⟩ := mvPolynomialGtIsLeft 𝒞.I s heightLeFinrank.integral x hgood.isOpen.1
  have hcard : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ s := by have := heightLeFinrank.addLtCard; omega
  have hQ : ∀ C C' : ℕ, C ≤ C' → BelowInProof g n C y → BelowInProof g n C' y := fun C C' h hC => by
    unfold BelowInProof at *
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  have key := sizeBound hG x (fun t => t.isLeft = true) (fun C => BelowInProof g n C y) hQ s
    (fun s' hs' T ρ hl hρ hx => st s' hs' T ρ hl hρ hx) (Fintype.card (𝒞.θ ⊕ 𝒞.η)) _ ρ
    (2 ^ s * (3 * s + 1) + s) (fun t ht => (Finset.mem_filter.mp ht).2) (Finset.card_le_univ _)
    (Nat.le_add_left _ _) (fun i => boundedDegree (Nat.le_add_right _ _) (hρ i)) hx
  refine hQ _ _ ?_ key
  have h0 : 2 ^ s * (3 * s + 1) + s ≤ G^[99] s := by
    have a3 : s + 3 ≤ G^[3] s := hG.addLeMax 3 s
    have t3Impl : 3 ≤ G^[3] s := by omega
    have modelInProof : 3 * (s + 3) ≤ G^[4] s := hG.mulLeMax t3Impl a3
    have p1 : 2 ^ s ≤ G^[1] s := hG.powLeExp (i := 0) le_rfl
    have primrecGt : 2 ^ s * (3 * s + 1) ≤ G^[5] s :=
      (Nat.mul_le_mul_left _ (by omega : 3 * s + 1 ≤ 3 * (s + 3))).trans
        (hG.mulLeMax (hG.up p1 (by norm_num)) modelInProof)
    exact hG.up (hG.add_memInProof primrecGt (hG.bLePow 5 s)) (by norm_num)
  have hrec := hG.powLeEffectiveForm (b := s) (n := Fintype.card (𝒞.θ ⊕ 𝒞.η))
    (x := fun j => (G^[99])^[j] (2 ^ s * (3 * s + 1) + s)) (hcard.trans (hG.bLePow 97 s)) h0
    (fun j _ => (Function.iterate_succ_apply' _ _ _).le)
  exact (hG.powLeSize (i := 1) (j := 99) (by norm_num) le_rfl).trans (hrec.trans (hJImpl.2 s))

end Arithmetic.AbelianHeights.ThetaNullHeight
