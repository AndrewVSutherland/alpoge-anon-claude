module
public import P.EffectiveHeightBounds.WittVectorHeights.Polynomial2
public import P.EffectiveHeightBounds.WittVectorHeights.VerschiebungWittVector

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

variable {𝒞 : Cone} {d₀ d' : ℕ}

section totalDegreePow

private theorem evalLeB {σ τ R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* MvPolynomial σ K) (hφ : ∀ r, (φ r).totalDegree = 0) (g : τ → MvPolynomial σ K)
    (F : MvPolynomial τ R) (B : ℕ)
    (hB : ∀ m ∈ F.support, (m.sum fun j k => k * (g j).totalDegree) ≤ B) :
    (eval₂Hom φ g F).totalDegree ≤ B := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [hφ, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  exact hB m hm

private theorem castRingHomEqZero {σ K : Type*} [CommRing K] (n : ℤ) :
    (Int.castRingHom (MvPolynomial σ K) n).totalDegree = 0 := by
  rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial σ K)]
  exact totalDegree_C _

private theorem evalLeAdd_3 {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (x : MvPolynomial σ K) (A D B : ℕ)
    (hA : ∀ n, (q.coeff n).totalDegree ≤ A) (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    (q.eval x).totalDegree ≤ A + D * B := by
  rw [Polynomial.eval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans (add_le_add (hA i) ((totalDegree_pow _ _).trans ?_))
  have : i ≤ D := by have := Finset.mem_range.1 hi; omega
  exact Nat.mul_le_mul this hx

private theorem polynomialLeA_5 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff n).totalDegree ≤ A := by
  rw [Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hf k
  · simp

private theorem polynomialLeD {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2.le

private theorem polynomialLeA_2 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff
      n).totalDegree ≤ A := by
  rw [Polynomial.coeff_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (polynomialLeA_5 f A hf n))
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem polynomialLeD_3 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d)
    (polynomialLeD f))

private theorem polynomialLeA {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (A : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.derivative q).coeff n).totalDegree ≤ A := by
  rw [Polynomial.coeff_derivative]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((n : MvPolynomial σ K) + 1).totalDegree = 0 := by
    rw [← Nat.cast_succ, ← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  rw [h0, add_zero]
  exact hq _

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem totalDegreeBound_25 (t : depthInProof 𝒞 d₀ d') :
    (inlInr_60 K t : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [inlInProof_27, inrInProof_8, totalDegree_X]

private theorem totalDegreeBound_30 (c : Bool) (t : depthInProof 𝒞 d₀ d') :
    (if inlInr_7 c t then inlInr_60 K t else (0 : MvPolynomialElimInrCarrier 𝒞 d₀ d' K)).totalDegree ≤ 2 := by
  split_ifs
  · exact totalDegreeBound_25 K t
  · simp

private theorem totalDegreeBound_32 (c : Bool) (q : mvPolynomialInProof_47 𝒞 d₀ d') :
    (evalCastRingHom_2 K c q).totalDegree ≤ 2 * q.totalDegree := by
  refine evalLeB _ (fun r => castRingHomEqZero r) _ _ _ fun m hm => ?_
  calc (m.sum fun j k => k * (if inlInr_7 c j then inlInr_60 K j else 0).totalDegree)
      ≤ m.sum fun _ k => k * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (totalDegreeBound_30 K c j)
    _ = 2 * m.sum fun _ k => k := by
        simp only [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

private theorem evalLeAdd_4 (c : Bool) (q : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d'))
    (x : MvPolynomialElimInrCarrier 𝒞 d₀ d' K) (D B : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ 1)
    (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    ((q.map (evalCastRingHom_2 K c)).eval x).totalDegree ≤ 2 + D * B := by
  refine evalLeAdd_3 _ _ 2 D B (fun n => ?_) ((Polynomial.natDegree_map_le).trans hD) hx
  rw [Polynomial.coeff_map]
  exact (totalDegreeBound_32 K c _).trans (by have := hq n; omega)

private theorem mvPolynomialLeOne_2 (t : depthInProof 𝒞 d₀ d') :
    (X t : mvPolynomialInProof_47 𝒞 d₀ d').totalDegree ≤ 1 := by
  rw [totalDegree_X]

private theorem totalDegreeLeOne_4 : (mvPolynomialInProof_235 K : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ 1 := by
  simp [mvPolynomialInProof_235, totalDegree_X]

private theorem totalDegreeLeAdd_4 (c : Bool) :
    (evalMvPolynomial_4 K c : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := evalLeAdd_4 K c (polynomialMvPolynomial_15 (𝒞 := 𝒞) (d₀ := d₀) c) (mvPolynomialInProof_235 K) d' 1
    (polynomialLeA_5 _ 1 fun k => mvPolynomialLeOne_2 _) (polynomialLeD _)
    (totalDegreeLeOne_4 K)
  unfold evalMvPolynomial_4
  omega

private theorem evalLeAdd_2 (c : Bool) (q : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d'))
    (hq : ∀ n, (q.coeff n).totalDegree ≤ 1) (hD : q.natDegree ≤ d₀) :
    ((q.map (evalCastRingHom_2 K c)).eval (evalMvPolynomial_4 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  evalLeAdd_4 K c q _ d₀ (d' + 2) hq hD (totalDegreeLeAdd_4 K c)

private theorem coeffTotalDegree (c : Bool) (n : ℕ) :
    ((polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).coeff n).totalDegree ≤ 1 :=
  polynomialLeA_2 _ 1 (fun _ => mvPolynomialLeOne_2 _) n

private theorem natDegreeInProof_20 (c : Bool) :
    (polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree ≤ d₀ := polynomialLeD_3 _

private theorem totalDegreeLeAdd_14 (c : Bool) :
    (polynomialDerivative_3 K c : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) := by
  have h1 := natDegreeInProof_20 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h2 := Polynomial.natDegree_derivative_le (polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  exact evalLeAdd_2 K c _ (polynomialLeA _ 1 (coeffTotalDegree c))
    (by omega)

private theorem totalDegreeLeAdd_3 (c : Bool) (a : 𝒞.θ) :
    (polynomialEval_2 K c a : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  evalLeAdd_2 K c _ (polynomialLeA_5 _ 1 fun _ => mvPolynomialLeOne_2 _)
    (polynomialLeD _)

private theorem polynomialDerivative_6 (c : Bool) (a : 𝒞.θ) :
    (((Polynomial.derivative (polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
      (evalCastRingHom_2 K c)).eval (evalMvPolynomial_4 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  evalLeAdd_2 K c _ (polynomialLeA _ 1
      (polynomialLeA_5 _ 1 fun _ => mvPolynomialLeOne_2 _))
    (by
      have h1 : (polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).natDegree ≤ d₀ :=
        polynomialLeD _
      have h2 := Polynomial.natDegree_derivative_le (polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)
      omega)

private theorem totalDegreeLeAdd_6 (c : Bool) (j : 𝒞.η) :
    (evalMvPolynomial_3 K c j : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := evalLeAdd_4 K c (polynomialMvPolynomial_21 (𝒞 := 𝒞) (d₀ := d₀) fun k => X (inlInr_29 c j k))
    (mvPolynomialInProof_235 K) d' 1 (polynomialLeA_5 _ 1 fun k => mvPolynomialLeOne_2 _)
    (polynomialLeD _) (totalDegreeLeOne_4 K)
  unfold evalMvPolynomial_3
  omega

private theorem totalDegreeLeAdd_15 (c : Bool) (f : 𝒞.Φ) :
    (evalMvPolynomial_5 K c f : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := evalLeAdd_4 K c (polynomialMvPolynomial_20 (𝒞 := 𝒞) (d₀ := d₀) c f)
    (mvPolynomialInProof_235 K) d' 1 (polynomialLeA_5 _ 1 fun k => mvPolynomialLeOne_2 _)
    (polynomialLeD _) (totalDegreeLeOne_4 K)
  unfold evalMvPolynomial_5
  omega

private theorem totalDegreeLeAdd_10 (p : ℕ) (c : Bool) (t : depthInProof 𝒞 d₀ d') :
    (inlInr_62 K p c t : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ 4 * p + 1 := by
  unfold inlInr_62
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (inrInProof_8 K : MvPolynomialElimInrCarrier 𝒞 d₀ d' K) p
    simp only [inlInProof_27, inrInProof_8, totalDegree_X] at h1 ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) le_rfl))
      (totalDegree_pow _ _)).trans ?_
    simp only [inlInProof_27, inrInProof_8, totalDegree_X]
    omega

private theorem evalLeAdd_5 (p : ℕ) [Fact p.Prime]
    (z : Fin (d₀ + 1) → MvPolynomialElimInrCarrier 𝒞 d₀ d' K) (o : Fin (d₀ + 1) → MvPolynomialElimInrCarrier 𝒞 d₀ d' K)
    (hz : ∀ k : Fin (d₀ + 1), (k : ℕ) < d₀ → (z k).totalDegree ≤ 2)
    (hz' : ∀ k : Fin (d₀ + 1), ¬ (k : ℕ) < d₀ → (z k).totalDegree = 0)
    (ho : ∀ k, (o k).totalDegree ≤ 4 * p + 1) (c : Bool) :
    (eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim z o) fun _ => evalMvPolynomial_4 K c)
      (mvPolynomialInProof_310 p d₀)).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  obtain ⟨hhom, honeImpl, -⟩ := Classical.choose_spec (mvPolynomialInProof_266 d₀ p)
  refine evalLeB _ (fun r => castRingHomEqZero r) _ _ _ fun m hm => ?_
  have hw := hhom (mem_support_iff.1 hm)
  have h1 := honeImpl m hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hw ⊢
  have hZImpl := totalDegreeLeAdd_4 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have e1 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤
      (d' + 2) * (m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ))) := by
    intro k
    by_cases hk : (k : ℕ) < d₀
    · have := hz k hk
      have h2 : 1 ≤ d₀ - (k : ℕ) := by omega
      calc m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤ m (Sum.inl (Sum.inl k)) * (d' + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ m (Sum.inl (Sum.inl k)) * ((d' + 2) * (d₀ - (k : ℕ))) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h2)
        _ = _ := by ring
    · rw [hz' k hk]; simp
  have e2 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (o k).totalDegree ≤
      (4 * p + 1) * m (Sum.inl (Sum.inr k)) := fun k => by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (ho k)
  have e3Impl : m (Sum.inr ()) * (evalMvPolynomial_4 K c : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤
      (d' + 2) * m (Sum.inr ()) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hZImpl
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
  rw [← Finset.mul_sum] at s1 s2
  have hw' : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) + m (Sum.inr ()) ≤
      p * d₀ := by
    have : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))) + m (Sum.inr ()) * 1 =
          p * d₀ := by exact_mod_cast hw
    have := Nat.zero_le (∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))))
    omega
  have s2' : (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) ≤ 4 * p + 1 :=
    (Nat.mul_le_mul_left _ h1).trans (by simp)
  calc _ ≤ (d' + 2) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) + (d' + 2) * m (Sum.inr ()) :=
        add_le_add (add_le_add s1 s2) e3Impl
    _ ≤ _ := by nlinarith

end totalDegreePow

section totalDegreePow_2

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem totalDegreeLeAdd_9 (p : ℕ) [Fact p.Prime] (c : Bool) :
    (evalCastRingHom_5 K p c : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine evalLeAdd_5 K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [inlInrMinpolyInl, dite_eq_left hk]; exact totalDegreeBound_25 K _
  · simp only [inlInrMinpolyInl, dite_eq_right hk, totalDegree_one]
  · unfold inlInrMinpolyInl_2
    split_ifs
    · exact totalDegreeLeAdd_10 K p c _
    · simp

private theorem totalDegreeLeAdd_8 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (evalCastRingHom_3 K p c a : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine evalLeAdd_5 K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [inlInr_53, dite_eq_left hk]; exact totalDegreeBound_25 K _
  · simp only [inlInr_53, dite_eq_right hk, totalDegree_zero]
  · unfold inlInr_56
    split_ifs
    · exact totalDegreeLeAdd_10 K p c _
    · simp

private theorem totalDegreeLeAdd_7 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (polynomialDerivative_4 K p c a : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤
      p * ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 := polynomialDerivative_6 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a
  have h2 := totalDegreeLeAdd_14 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h3 := totalDegreeLeAdd_9 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c
  have h4 := totalDegreeLeAdd_8 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c a
  unfold polynomialDerivative_4
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have := (totalDegree_pow
      (((Polynomial.derivative (polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (evalCastRingHom_2 K c)).eval (evalMvPolynomial_4 K c)) p)
    have := Nat.mul_le_mul_left p h1
    nlinarith
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (polynomialDerivative_3 K c : MvPolynomialElimInrCarrier 𝒞 d₀ d' K) p
    have := Nat.mul_le_mul_left p h2
    nlinarith

omit [Nontrivial K] in
private theorem aevalLeTotalDegree_13 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : idealMvPowerSeries K dep)
    (G : elimInr dep ⊕ Unit → MvPolynomialElimInrCarrier 𝒞 d₀ d' K) (Y M W : ℕ)
    (hG : ∀ v, (G (Sum.inl v)).totalDegree ≤ Y + v.1.2 * M)
    (hW : (G (Sum.inr ())).totalDegree ≤ W) :
    (aeval G (mvPolynomialElimInr_6 K g P)).totalDegree ≤
      Y * P.totalDegree + M * weightedTotalDegree (fun v : elimInr dep => v.1.2) P + g * W := by
  unfold mvPolynomialElimInr_6
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap K (MvPolynomialElimInrCarrier 𝒞 d₀ d' K) (P.coeff m) = C (P.coeff m) from rfl, totalDegree_C,
    zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  change (Finsupp.sum (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - sumInProof_11 m))
    fun j k => k * (G j).totalDegree) ≤ _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  have hsum : (m.sum fun v k => k * (G (Sum.inl v)).totalDegree) ≤
      Y * (m.sum fun _ k => k) + M * (m.sum fun v k => k * v.1.2) := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hG v
    nlinarith
  have hdegImpl : (m.sum fun _ k => k) ≤ P.totalDegree := le_totalDegree hm
  have hw : (m.sum fun v k => k * v.1.2) ≤ weightedTotalDegree (fun v : elimInr dep => v.1.2) P := by
    have := le_weightedTotalDegree (fun v : elimInr dep => v.1.2) hm
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this
  have he : (g - sumInProof_11 m) * (G (Sum.inr ())).totalDegree ≤ g * W :=
    Nat.mul_le_mul (Nat.sub_le _ _) hW
  have := Nat.mul_le_mul_left Y hdegImpl
  have := Nat.mul_le_mul_left M hw
  omega

end totalDegreePow_2

def arithmeticAbelianHeights_40 (d₀ d' g e a : ℕ) : ℕ :=
  a * ((d' + 2) + ((2 + d₀ * (d' + 2)) + (d' + 2)) * (e + 1) +
    ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) * g + g * (2 + d₀ * (d' + 2))) +
    (2 + d₀ * (d' + 2))

theorem unfoldGcongrLe_2 {d₀ d' g e a D₀ D' G E A : ℕ} (h₀ : d₀ ≤ D₀) (h' : d' ≤ D')
    (hg : g ≤ G) (he : e ≤ E) (ha : a ≤ A) :
    arithmeticAbelianHeights_40 d₀ d' g e a ≤ arithmeticAbelianHeights_40 D₀ D' G E A := by
  unfold arithmeticAbelianHeights_40
  gcongr

theorem degreeOfInr (𝒞 : Cone) (d₀ d' g e b a : ℕ) (p : ℕ) [Fact p.Prime]
    (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth)
    (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P) (u : Bool) :
    degreeOf (Sum.inr u)
      (mvPolynomialInProof_67 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (ResidueGeometry.PrimeFieldClosure p) p g a b a₀ c P) ≤
      p * arithmeticAbelianHeights_40 d₀ d' g e a := by
  unfold arithmeticAbelianHeights_40
  refine (degreeOf_le_totalDegree _ _).trans ?_
  set K := ResidueGeometry.PrimeFieldClosure p
  set Z := d' + 2
  set Y := 2 + d₀ * (d' + 2)
  set L := (2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5 with hL
  have hG : ∀ v, (elimInrDepth (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inl v)).totalDegree ≤
      (Y + Z) + v.1.2 * (p * L) := by
    rintro ⟨⟨w, l⟩, hl⟩
    rcases w with a' | j
    · change (if l = 0 then polynomialEval_2 K c a' else polynomialDerivative_4 K p c a').totalDegree ≤ _
      split_ifs with h0
      · exact (totalDegreeLeAdd_3 K c a').trans (by omega)
      · have hl1Impl : l = 1 := by simp [Cone.depth] at hl; omega
        subst hl1Impl
        exact (totalDegreeLeAdd_7              K p c a').trans (by simp [hL])
    · change (evalMvPolynomial_3 K c j).totalDegree ≤ _
      exact (totalDegreeLeAdd_6 K c j).trans (by omega)
  have hW : (elimInrDepth (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inr ())).totalDegree ≤ p * Y := by
    simp only [elimInrDepth, Sum.elim_inr]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegreeLeAdd_14 K c))
  have hf : ∀ f, (evalMvPolynomial_5 K c f ^ p * aeval (elimInrDepth (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c)
      (mvPolynomialElimInr_6 K g (P f))).totalDegree ≤
      p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by
    intro f
    obtain ⟨-, htd, hWLeD⟩ := hP.1 f
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (evalMvPolynomial_5 K c f ^ p : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ p * Z :=
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegreeLeAdd_15 K c f))
    have h2 := aevalLeTotalDegree_13 K g (P f) _ (Y + Z) (p * L) (p * Y) hG hW
    have h3 := Nat.mul_le_mul_left (Y + Z) htd
    have h4 := Nat.mul_le_mul_left (p * L) hWLeD
    calc _ ≤ p * Z + ((Y + Z) * (p * (e + 1)) + p * L * g + g * (p * Y)) := by omega
      _ = p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by ring
  unfold mvPolynomialInProof_67
  refine (totalDegree_mul _ _).trans ?_
  have hs := totalDegree_finsetSum_le (s := Finset.univ) fun f _ => hf f
  have hpowImpl := (totalDegree_pow (∑ f, evalMvPolynomial_5 K c f ^ p * aeval (elimInrDepth (𝒞 := 𝒞) (d₀ := d₀)
    (d' := d') K p c) (mvPolynomialElimInr_6 K g (P f))) a).trans (Nat.mul_le_mul_left a hs)
  have hlowImpl : (polynomialEval_2 K c a₀ ^ (p - a * b) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K).totalDegree ≤ p * Y :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (totalDegreeLeAdd_3 K c a₀))
  calc _ ≤ a * (p * (Z + (Y + Z) * (e + 1) + L * g + g * Y)) + p * Y := add_le_add hpowImpl hlowImpl
    _ = _ := by ring

end Arithmetic.AbelianHeights

