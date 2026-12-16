module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype Matrix
open scoped Nat

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegreeMvPolynomial_3 {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := h
  exact ⟨H, hH, boundedDegree hB hg, hz⟩

theorem famInProof_5 {E : FieldCharZeroCharZeroQuotData} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.FamImpl g w) (hg : g ≤ g') :
    E.FamImpl g' w :=
  ⟨h.1.trans hg, h.2.1.trans hg, fun l => algOfSize (h.2.2 l) hg⟩

theorem aevalGtElim {ι K : Type} [Field K] [CharZero K] (w : ι → K) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ gen w := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ (Set.range w) ⟨i, rfl⟩)

theorem mvPolynomialEqAeval_51 {ι K : Type} [Field K] [CharZero K] (w : ι → K) {z : K}
    (hz : z ∈ subalgebraInProof_16 w) : ∃ d : ℕ, 0 < d ∧ ∃ P : MvPolynomial ι ℤ, (d : K) * z = aeval w P := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_pos, X i, by simp⟩
  | algebraMap r =>
    refine ⟨r.den, r.den_pos, C r.num, ?_⟩
    have h : ((r.den : ℚ) * r : ℚ) = r.num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num r
    have h' := congrArg (fun q : ℚ => (q : K)) h
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h'
    simpa [Algebra.algebraMap_eq_smul_one, Rat.smul_def] using h'
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, C (d₂ : ℤ) * P₁ + C (d₁ : ℤ) * P₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    linear_combination (d₂ : K) * e₁ + (d₁ : K) * e₂
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, P₁ * P₂, ?_⟩
    simp only [map_mul, Nat.cast_mul]
    linear_combination ((d₂ : K) * y) * e₁ + aeval w P₁ * e₂

private theorem mvPolynomialEqAlgebraMap {ι κ K : Type} [Fintype κ] [Field K] [CharZero K] (w : ι → K)
    (a : κ → subalgebraInProof_16 w) : ∃ D : ℕ, 0 < D ∧ ∃ P : κ → MvPolynomial ι ℤ, ∀ j, (D : K) * a j = aeval w (P j) := by
  choose d hd P hP using fun j => mvPolynomialEqAeval_51 w (a j).2
  classical
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => hd j, fun j => C (((∏ j, d j) / d j : ℕ) : ℤ) * P j, fun j => ?_⟩
  have hdvd : d j ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have hcast : ((((∏ j, d j) / d j : ℕ)) : K) * (d j : K) = ((∏ j, d j : ℕ) : K) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  simp only [map_mul, map_natCast, ← hP j]
  rw [← hcast, mul_assoc]

theorem valuationConditionElim : LiftEtaleCoordinatesCondition_2 := by
  intro G G' hL hgateInProof arithmeticAllDegreesForm hPBound_6
  have hG : ValuationCondition G := hL.1
  have arithmeticInProof_372 : MatrixMvPolynomialCondition_5 G := hgateInProof.2.2.1
  intro E g ι κ μ _ _ _ w v x hw hvImpl hx hκ ⟨a, ha⟩
  classical
  let v' : Option κ × μ → E.K := fun p => p.1.elim (x p.2) fun j => v (j, p.2)
  have hDerivativeIdentity_2 : g < G g := hG.valuationStrictBound_2 g
  have hFamEqBy_7 : E.FamImpl (G g) v' := by
    refine ⟨hw.1.trans hDerivativeIdentity_2.le, ?_, ?_⟩
    · have h1 : card (κ × μ) ≤ g := hvImpl.2.1
      have h2 : card μ ≤ g := hx.2.1
      have h3 : g + g ≤ G g := by simpa using hG.add_memInProof (i := 0) (b := g) le_rfl le_rfl
      simp only [card_prod, card_option] at h1 ⊢
      nlinarith
    · rintro ⟨_ | j, s⟩
      · exact algOfSize (hx.2.2 s) hDerivativeIdentity_2.le
      · exact algOfSize (hvImpl.2.2 (j, s)) hDerivativeIdentity_2.le
  obtain ⟨m, A, hA, hiff⟩ := hPBound_6 E (G g) ι (Option κ) μ w v' (famInProof_5 hw hDerivativeIdentity_2.le) hFamEqBy_7
    (by simp only [card_option]; omega)
  obtain ⟨f, hf, hgen⟩ := arithmeticAllDegreesForm E (G g) ι w (famInProof_5 hw hDerivativeIdentity_2.le)
  have mulLeAdd : ∀ i, ∑ j : κ, aeval w (A i (some j)) * (a j : E.K) = aeval w (A i none) := by
    have hmem : ∀ o : Option κ, (o.elim (-1) fun j => (a j : E.K)) ∈ gen w := by
      rintro (_ | j)
      · exact neg_mem (one_mem _)
      · exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ (a j).2
    have aevalElim_16 := (hiff _ hmem).1 fun s => by simp [v', Fintype.sum_option, ha s]
    intro i
    have hi := aevalElim_16 i
    simp only [Fintype.sum_option, Option.elim] at hi
    linear_combination hi
  obtain ⟨D, hD, P, hP⟩ := mvPolynomialEqAlgebraMap w a
  let F : Fin m → MvPolynomial ι ℤ := fun i => ∑ j, A i (some j) * P j - (D : MvPolynomial ι ℤ) * A i none
  have hByIdentity_200 : ∀ i, F i ∈ evalEqZero_4 w := by
    intro i
    rw [RingHom.mem_ker]
    simp only [F, map_sub, map_sum, map_mul, map_natCast, ← hP]
    rw [← mulLeAdd i, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose e he using fun i => hgen (F i) (hByIdentity_200 i)
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 (he i)
  let M : Matrix (Fin m) (κ ⊕ Fin m × Fin (G (G g))) (MvPolynomial ι ℤ) :=
    Matrix.of fun i col => Sum.elim (fun j => A i (some j)) (fun p => if p.1 = i then f p.2 else 0) col
  let b : Fin m → MvPolynomial ι ℤ := fun i => A i none
  have hn2 : (G (G g) + 2) ^ 2 ≤ G (G (G g)) := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (G (G g)))
  have finsuppSingle_53 : MatrixDerivationCondition (G (G (G g))) M := by
    refine ⟨?_, ?_⟩
    · have h := hA.1
      simp only [card_sum, card_prod, card_fin, card_option] at h ⊢
      have hm : m ≤ (G (G g)) := by omega
      nlinarith [Nat.mul_le_mul_right (G (G g)) hm]
    · rintro i (j | ⟨i', k⟩)
      · exact boundedDegree (hA.2 i (some j)) (hG.valuationStrictBound_2 (G (G g))).le
      · simp only [M, Matrix.of_apply, Sum.elim_inr]
        split_ifs
        · exact boundedDegree (hf k).2 (hG.valuationStrictBound_2 (G (G g))).le
        · exact boundedDegreeMvPolynomial_3 _
  have hb : ∀ i, Bounded (G (G (G g))) (b i) := fun i => boundedDegree (hA.2 i none) (hG.valuationStrictBound_2 (G (G g))).le
  have hMvPolynomialIdentity_89 : ∃ y, M.map (mvPolynomialInProof_39 ℚ) *ᵥ y = mvPolynomialInProof_39 ℚ ∘ b := by
    refine ⟨Sum.elim (fun j => C (1 / (D : ℚ)) * mvPolynomialInProof_39 ℚ (P j))
      (fun p => -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e p.1 : ℕ) : ℚ))) * mvPolynomialInProof_39 ℚ (c p.1 p.2))), ?_⟩
    funext i
    have hFi : mvPolynomialInProof_39 ℚ (F i) = ∑ j, mvPolynomialInProof_39 ℚ (A i (some j)) * mvPolynomialInProof_39 ℚ (P j) -
        (D : MvPolynomial ι ℚ) * mvPolynomialInProof_39 ℚ (A i none) := by
      simp only [F, map_sub, map_sum, map_mul, map_natCast]
    have hci : ∑ k, mvPolynomialInProof_39 ℚ (c i k) * mvPolynomialInProof_39 ℚ (f k) =
        (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) * mvPolynomialInProof_39 ℚ (F i) := by
      have h := congrArg (mvPolynomialInProof_39 ℚ) (hc i)
      simp only [map_sum, map_mul, nsmul_eq_mul, map_natCast] at h
      exact h
    have hCD : C (1 / (D : ℚ)) * (D : MvPolynomial ι ℚ) = 1 := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul, one_div, inv_mul_cancel₀ (by positivity), C_1]
    have hE : C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) =
        C (1 / (D : ℚ)) := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul]
      congr 1
      have : (((G (G g)) ! ^ e i : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    simp only [mulVec, dotProduct, Matrix.map_apply, M, b, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_prod_type, Function.comp_apply, apply_ite (mvPolynomialInProof_39 ℚ), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hFi] at hci
    have hX : ∑ j, mvPolynomialInProof_39 ℚ (A i (some j)) * (C (1 / (D : ℚ)) * mvPolynomialInProof_39 ℚ (P j)) =
        C (1 / (D : ℚ)) * ∑ j, mvPolynomialInProof_39 ℚ (A i (some j)) * mvPolynomialInProof_39 ℚ (P j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hY : ∑ k, mvPolynomialInProof_39 ℚ (f k) * -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * mvPolynomialInProof_39 ℚ (c i k)) =
        -C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * ∑ k, mvPolynomialInProof_39 ℚ (c i k) * mvPolynomialInProof_39 ℚ (f k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hX, hY, hci]
    linear_combination ((D : MvPolynomial ι ℚ) * mvPolynomialInProof_39 ℚ (A i none) -
      ∑ j, mvPolynomialInProof_39 ℚ (A i (some j)) * mvPolynomialInProof_39 ℚ (P j)) * hE + mvPolynomialInProof_39 ℚ (A i none) * hCD
  obtain ⟨N, y, hN, hNle, hyBImpl, hy⟩ := arithmeticInProof_372 (G (G (G g))) ι (Fin m) (κ ⊕ Fin m × Fin (G (G g))) M b finsuppSingle_53 hb hMvPolynomialIdentity_89
  have hle : ∀ t, t ≤ G (G (G (G g))) → t ≤ G' g := fun t ht => hL.le (i := 4) (b := g) ht (by norm_num)
  refine ⟨N, fun j => y (Sum.inl j), hN, hle N hNle, fun j => boundedDegree (hyBImpl _) (hle _ le_rfl), ?_⟩
  have hz : ∀ i, ∑ j : κ, aeval w (A i (some j)) * aeval w (y (Sum.inl j)) = (N : E.K) * aeval w (A i none) := by
    intro i
    have h := congrArg (aeval w) (congrFun hy i)
    have h0 : ∀ p : Fin m × Fin (G (G g)), aeval w (M i (Sum.inr p)) = 0 := by
      rintro ⟨i', k⟩
      simp only [M, Matrix.of_apply, Sum.elim_inr]
      split_ifs
      · exact RingHom.mem_ker.1 (hf k).1
      · exact map_zero _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, map_add, map_sum, map_mul, h0, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.smul_apply, nsmul_eq_mul] at h
    simpa [M, b] using h
  have hmemImpl : ∀ o : Option κ, (o.elim (-(N : E.K)) fun j => aeval w (y (Sum.inl j))) ∈ gen w := by
    rintro (_ | j)
    · exact neg_mem (natCast_mem _ N)
    · exact aevalGtElim w _
  have hs := (hiff _ hmemImpl).2 fun i => by
    simp only [Fintype.sum_option, Option.elim]
    rw [hz i]
    ring
  intro s
  have h := hs s
  simp only [Fintype.sum_option, Option.elim, v'] at h
  linear_combination (-1 : E.K) * h

end Arithmetic.EffectiveAlgebra
