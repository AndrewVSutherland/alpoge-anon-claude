module
public import P.SmallPlaneModels.ChartEquations.SIdentity
public import P.SmallPlaneModels.ChartEquations.Subring
public import P.SmallPlaneModels.ChartEquations.AevalAevalLeNatDegreeOfNeZero

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

section Triangle

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def subringInProof_172 (D n : ℕ) (u v : A) (t : Fin (D + 1) × Fin n) : A :=
  if (t.1 : ℕ) + t.2 ≤ D then u ^ (t.1 : ℕ) * v ^ (t.2 : ℕ) else 0

def subringInProof_453 (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : R[X][Y] :=
  ∑ t, if (t.1 : ℕ) + t.2 ≤ D then C (C (c t) * X ^ (t.1 : ℕ)) * Y ^ (t.2 : ℕ) else 0

theorem aevalAevalEqSum_2 (u v : A) (D n : ℕ) (c : Fin (D + 1) × Fin n → R) :
    aevalAeval u v (subringInProof_453 D n c) = ∑ t, c t • subringInProof_172 D n u v t := by
  simp only [subringInProof_453, subringInProof_172, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [Algebra.smul_def, mul_assoc]

theorem degreeLtN_3 (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : (subringInProof_453 D n c).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun t _ => ?_
  split_ifs
  · rw [mem_degreeLT]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast t.2.2)
  · exact Submodule.zero_mem _

theorem coeffCondition_68 (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : CoeffCondition_5 D (subringInProof_453 D n c) := by
  refine CoeffCondition_5.mprInProof _ fun t _ => ?_
  split_ifs with ht
  · refine ((coeffCondition_9 (natDegree_C_mul_X_pow_le _ _)).mul (coeffCondition_10.pow _)).mono ?_
    omega
  · intro i j hij
    simp at hij

theorem qEqCoeff_2 {D n : ℕ} {q : R[X][Y]} (hq : q.degree < n) (hD : CoeffCondition_5 D q) :
    q = subringInProof_453 D n fun t => (q.coeff t.2).coeff t.1 := by
  have hsum {T : Type} [CommRing T] {r : T[X]} {m : ℕ} (h : r.degree < m) :
      ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
    (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)
  have hc (j : ℕ) : ((q.coeff j)).degree < (D + 1 : ℕ) :=
    degree_le_natDegree.trans_lt <| by
      have := hD.coeffLeSub j
      exact_mod_cast (show (q.coeff j).natDegree < D + 1 by omega)
  conv_lhs => rw [← hsum hq]
  simp only [subringInProof_453, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hsum (hc j)]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : (q.coeff j).coeff i = 0 := by
      by_contra h0
      exact h (hD _ _ h0)
    simp [this]

end Triangle

theorem submoduleIdentity_106 {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} (w : ι → K) (c : K) :
    Submodule.span F (Set.range fun a => w a * c) =
      (Submodule.span F (Set.range w)).map (LinearMap.mulRight F c) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

namespace BaseRedAlgebraMapOnFunData

variable {g d : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

abbrev SubringCarrier_2 (g k : ℕ) : Type :=
  (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ⊕ (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8))

def elimAevalAeval (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) (k : ℕ) : SubringCarrier_2 g k → X.K :=
  Sum.elim
    (fun t => subringInProof_172 _ _ (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) t /
      aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (derivative G) ^ (k * (8 * g - 8)))
    fun t => -(subringInProof_172 _ _ (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) t *
      (derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la')) / derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la))) ^ k /
      aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) (derivative G') ^ (k * (8 * g - 8)))

theorem submoduleEqBijectiveKer (hg : 2 ≤ g) (h : X.AlgebraMapMapRingHomCondition e la G) (h' : X.AlgebraMapMapRingHomCondition e la' G')
    (hcov : X.ElimCondition_2 e la la' G G') {k : ℕ} (hk : 0 < k) {ι : Type}
    (z : ι → SubringCarrier_2 g k → X.F)
    (hz : ∀ c, ∑ i, c i • elimAevalAeval e la la' G G' k i = 0 ↔ c ∈ Submodule.span X.F (Set.range z)) :
    Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • elimAevalAeval e la la' G G' k (Sum.inl t)) *
      derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ^ k) = X.bijectiveKer k := by
  obtain ⟨-, hY, hD⟩ := h.lamNeZero
  obtain ⟨-, hY', hD'⟩ := h'.lamNeZero
  let Φ : (SubringCarrier_2 g k → X.F) →ₗ[X.F] X.K := ∑ t, (LinearMap.proj (R := X.F) (φ := fun _ => X.F)
    (Sum.inl t : SubringCarrier_2 g k)).smulRight
    (elimAevalAeval e la la' G G' k (Sum.inl t) * derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ^ k)
  have hΦ : ∀ c, Φ c = (∑ t, c (Sum.inl t) • elimAevalAeval e la la' G G' k (Sum.inl t)) *
      derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ^ k := fun c => by
    simp [Φ, Finset.sum_mul]
  have hinr : ∀ c : SubringCarrier_2 g k → X.F, ∑ t, c (Sum.inr t) • elimAevalAeval e la la' G G' k (Sum.inr t) =
      -((∑ t, c (Sum.inr t) • subringInProof_172 _ _ (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) t) *
        (derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la')) / derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la))) ^ k /
        aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) (derivative G') ^ (k * (8 * g - 8))) :=
    fun c => by
      simp only [elimAevalAeval, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul,
        smul_div_assoc, smul_mul_assoc]
  have hrel : ∀ c : SubringCarrier_2 g k → X.F, ∑ i, c i • elimAevalAeval e la la' G G' k i = 0 ↔
      ∑ t, c (Sum.inl t) • elimAevalAeval e la la' G G' k (Sum.inl t) =
      (∑ t, c (Sum.inr t) • subringInProof_172 _ _ (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) t) *
        (derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la')) / derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la))) ^ k /
        aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) (derivative G') ^ (k * (8 * g - 8)) :=
    fun c => by rw [Fintype.sum_sum_type, hinr, ← sub_eq_add_neg, sub_eq_zero]
  have hinl : ∀ c : SubringCarrier_2 g k → X.F, ∑ t, c (Sum.inl t) • elimAevalAeval e la la' G G' k (Sum.inl t) =
      aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (subringInProof_453 _ _ fun t => c (Sum.inl t)) /
        aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (derivative G) ^ (k * (8 * g - 8)) :=
    fun c => by
      simp only [elimAevalAeval, Sum.elim_inl, aevalAevalEqSum_2, Finset.sum_div, smul_div_assoc]
  have hA : ∀ c, X.DegreeLtDegreeCoeffConditionLaData (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G k (Φ c)
      (subringInProof_453 _ _ fun t => c (Sum.inl t)) := fun c =>
    ⟨degreeLtN_3 _ _ _, coeffCondition_68 _ _ _, by rw [hΦ, hinl]; field_simp⟩
  have hB : ∀ c, ∑ i, c i • elimAevalAeval e la la' G G' k i = 0 →
      X.DegreeLtDegreeCoeffConditionLaData (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) G' k (Φ c)
        (subringInProof_453 _ _ fun t => c (Sum.inr t)) := fun c hc =>
    ⟨degreeLtN_3 _ _ _, coeffCondition_68 _ _ _, by
      rw [hΦ, (hrel c).1 hc, aevalAevalEqSum_2]
      simp only [div_pow]
      field_simp⟩
  have hspanImpl : Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • elimAevalAeval e la la' G G' k (Sum.inl t)) *
      derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ^ k) = (Submodule.span X.F (Set.range z)).map Φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext a
    exact (hΦ (z a)).symm
  rw [hspanImpl]
  refine le_antisymm ?_ fun s hs => ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact sMemBijectiveKer h h' hcov (hA (z a)) (hB (z a) ((hz _).2 (Submodule.subset_span ⟨a, rfl⟩)))
  obtain ⟨N, hN⟩ := h.existsCharZeroCharZeroOfInjective hg hk hs
  obtain ⟨N', hN'⟩ := h'.existsCharZeroCharZeroOfInjective hg hk hs
  let c : SubringCarrier_2 g k → X.F := Sum.elim (fun t => (N.coeff t.2).coeff t.1) fun t => (N'.coeff t.2).coeff t.1
  have e1 : aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (subringInProof_453 _ _ fun t => c (Sum.inl t)) =
      aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) N := by
    rw [qEqCoeff_2 (q := N) hN.degree_lt hN.coeffCondition_5]
    rfl
  have e2 : ∑ t, c (Sum.inr t) • subringInProof_172 _ _ (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) t =
      aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) N' := by
    rw [qEqCoeff_2 (q := N') hN'.degree_lt hN'.coeffCondition_5, aevalAevalEqSum_2]
    rfl
  have n1 := eq_div_of_mul_eq (pow_ne_zero _ hD) hN.eq
  have n2Impl := eq_div_of_mul_eq (pow_ne_zero _ hD') hN'.eq
  refine ⟨c, (hz c).1 ((hrel c).2 ?_), ?_⟩
  · rw [hinl, e1, e2, n1, n2Impl]
    simp only [div_pow]
    field_simp
  · rw [hΦ, hinl, e1, n1]
    field_simp

end BaseRedAlgebraMapOnFunData

namespace subringInProof_64

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}

theorem sumMemSubring_2 {ι : Type} [Fintype ι] (c : ι → subringInProof_31 F H) {w : ι → ∀ o, K o}
    (hw : ∀ i, w i ∈ subringInProof_64 F H x y) :
    (fun o => ∑ i, (c i).1 o • w i o) ∈ subringInProof_64 F H x y := by
  convert sum_mem fun i (_ : i ∈ Finset.univ) => cardEqPow (c i) (hw i) using 1
  funext o
  simp [Finset.sum_apply]

end subringInProof_64

end Arithmetic.CurveReduction
