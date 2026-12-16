import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hInlGt
open Matrix

section TotalDegreeTopCondition
variable {W : Type} [CommRing W]
open Polynomial
def jjImpl (W : Type) [CommRing W] : W[X] →+* MvPowerSeries (Fin 1) W := eval₂RingHom MvPowerSeries.C (MvPowerSeries.X 0)
theorem mvPowerSeriesIdentity_35 (a : W) : jjImpl W (C a) = MvPowerSeries.C a := eval₂_C _ _
theorem mvPowerSeriesIdentity_42 : jjImpl W X = MvPowerSeries.X 0 := eval₂_X _ _
theorem mvPolynomialPolynomial_3 (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) := Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
theorem mvPowerSeriesEqCoeff (q : W[X]) (s : Fin 1 →₀ ℕ) : MvPowerSeries.coeff s (jjImpl W q) = q.coeff (s 0) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeff_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mvPowerSeriesIdentity_35, mvPowerSeriesIdentity_42, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, coeff_C_mul,
      coeff_X_pow]
    congr 2
    exact propext ⟨fun e => by rw [e, Finsupp.single_eq_same], fun e => e ▸ mvPolynomialPolynomial_3 s⟩
theorem mvPowerSeriesEqEvalRingHom : MvPowerSeries.constantCoeff.comp (jjImpl W) = evalRingHom 0 := Polynomial.ringHom_ext (by simp [mvPowerSeriesIdentity_35]) (by simp [mvPowerSeriesIdentity_42])
def psImpl (p : ℕ) (σ : W →+* W) : W[X] →+* W[X] := eval₂RingHom (C.comp σ) (X ^ p)
theorem natDegreeBound_41 (p : ℕ) (σ : W →+* W) (q : W[X]) : (psImpl p σ q).natDegree ≤ q.natDegree * p := by
  rw [show psImpl p σ = (expand W p : W[X] →+* W[X]).comp (mapRingHom σ) from Polynomial.ringHom_ext (by simp [psImpl]) (by simp [psImpl])]
  exact (natDegree_expand p _).trans_le (Nat.mul_le_mul_right _ natDegree_map_le)
theorem evalRingHomIdentity_2 (p : ℕ) (σ : W →+* W) : (evalRingHom 1).comp (psImpl p σ) = σ.comp (evalRingHom 1) :=
  Polynomial.ringHom_ext (by simp [psImpl]) (by simp [psImpl])
theorem polynomialRingHomExtEq {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (x : ∀ i, φ (.X i) = .X i ^ p) (c : ∀ a, φ (.C a) = .C (σ a)) : φ.comp (jjImpl W) = (jjImpl W).comp (psImpl p σ) :=
  Polynomial.ringHom_ext (by simp [psImpl, mvPowerSeriesIdentity_35, c]) (by simp [psImpl, mvPowerSeriesIdentity_42, x])
theorem mvPowerSeriesIff {a : W} {f : MvPowerSeries (Fin 1) W} : .C a ∣ f ↔ ∀ j, a ∣ MvPowerSeries.coeff (Finsupp.single 0 j) f := by
  refine ⟨fun ⟨g, e⟩ j => ⟨_, by rw [e, MvPowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨fun s => g (s 0), MvPowerSeries.ext fun s => ((congrArg (MvPowerSeries.coeff · f) (mvPolynomialPolynomial_3 s)).trans (e _)).trans
    (MvPowerSeries.coeff_C_mul s (fun s => g (s 0)) a).symm⟩
theorem aDvdEval {a : W} {q : W[X]} (h : .C a ∣ jjImpl W q) : a ∣ q.eval 1 := by
  obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff a q).2 fun j => by simpa [mvPowerSeriesEqCoeff] using mvPowerSeriesIff.1 h j
  simp
def matrixInProof_16 (d : ℕ) (f : MvPowerSeries (Fin 1) W) : Prop := ∃ q : W[X], q.natDegree ≤ d ∧ jjImpl W q = f
variable {d d' : ℕ} {f g : MvPowerSeries (Fin 1) W}
theorem botIffIntermediateField : matrixInProof_16 d f ↔ ∀ s : Fin 1 →₀ ℕ, d < s 0 → MvPowerSeries.coeff s f = 0 := by
  refine ⟨fun ⟨q, a, e⟩ s h => by rw [← e, mvPowerSeriesEqCoeff, coeff_eq_zero_of_natDegree_lt (a.trans_lt h)], fun h =>
    ⟨∑ j ∈ Finset.range (d + 1), monomial j (MvPowerSeries.coeff (Finsupp.single 0 j) f), natDegree_sum_le_of_forall_le _ _ fun j a =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 a)), MvPowerSeries.ext fun s => ?_⟩⟩
  simp only [mvPowerSeriesEqCoeff, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with a
  · rw [← mvPolynomialPolynomial_3]
  · exact (h s (by omega)).symm
theorem matrixInProof_16.mono (a : matrixInProof_16 d f) (h : d ≤ d') : matrixInProof_16 d' f := a.imp fun _ b => ⟨b.1.trans h, b.2⟩
theorem mvPolynomialLeC (a : W) : matrixInProof_16 d (.C a : MvPowerSeries (Fin 1) W) := ⟨C a, by simp, mvPowerSeriesIdentity_35 a⟩
theorem matrixMvPowerSeries (a : ℤ) : matrixInProof_16 d (a : MvPowerSeries (Fin 1) W) := ⟨a, by simp, map_intCast _ a⟩
theorem matrixInProof_16.add (a : matrixInProof_16 d f) (b : matrixInProof_16 d g) : matrixInProof_16 d (f + g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q + q', natDegree_add_le_of_degree_le a b, by rw [map_add, e, e']⟩
theorem matrixInProof_16.mul (a : matrixInProof_16 d f) (b : matrixInProof_16 d' g) : matrixInProof_16 (d + d') (f * g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q * q', natDegree_mul_le_of_le a b, by rw [map_mul, e, e']⟩
theorem matrixMembership_10 {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, matrixInProof_16 d (u i)) : matrixInProof_16 d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => matrixInProof_16.add) (by simpa using matrixMvPowerSeries 0) fun i _ => h i
theorem matrixMembership_11 {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, matrixInProof_16 d (u i)) : matrixInProof_16 (s.card * d) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrixMvPowerSeries 1
  | insert i s a ih => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, add_comm, add_mul, one_mul]; exact (h i).mul ih
theorem matrixInProof_16.finrankIdentity {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (e : φ.comp (jjImpl W) = (jjImpl W).comp (psImpl p σ)) (a : matrixInProof_16 d f) (N : ℕ) : matrixInProof_16 (d * p ^ N) ((φ ^ N) f) := by
  induction N with
  | zero => simpa using a
  | succ N ih =>
    obtain ⟨q, b, c⟩ := ih
    exact ⟨psImpl p σ q, (natDegreeBound_41 p σ q).trans (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ b), by
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ← c]; exact (RingHom.congr_fun e q).symm⟩
variable {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin 1) W)}
theorem totalDegreeLeC (a : ∀ i j, matrixInProof_16 d (M i j)) (b : ∀ i j, matrixInProof_16 d' (M' i j)) (i j) : matrixInProof_16 (d + d') ((M * M') i j) :=
  matrixMembership_10 Finset.univ fun k => (a i k).mul (b k j)
theorem detLeMul (a : ∀ i j, matrixInProof_16 d (M i j)) : matrixInProof_16 (n * d) M.det := by
  rw [det_apply']
  exact matrixMembership_10 _ fun σ => by simpa using (matrixMvPowerSeries (d := 0) _).mul (matrixMembership_11 Finset.univ fun i => a (σ i) i)
theorem matrixAdjugate (a : ∀ i j, matrixInProof_16 d (M i j)) (i j) : matrixInProof_16 (n * d) (M.adjugate i j) := by
  rw [adjugate_apply]
  refine detLeMul fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using matrixMvPowerSeries 1, by simpa using matrixMvPowerSeries 0, a u v]
theorem matrixIffNatDegree_2 {q : W[X]} : matrixInProof_16 d (jjImpl W q) ↔ q.natDegree ≤ d := ⟨fun h => natDegree_le_iff_coeff_eq_zero.2 fun j a => by
  simpa [mvPowerSeriesEqCoeff] using botIffIntermediateField.1 h (Finsupp.single 0 j) (by simpa using a), fun h => ⟨q, h, rfl⟩⟩
end TotalDegreeTopCondition

theorem mvPolynomialDistinct_4 {k : Type} [Field k] {n : ℕ} (S : Fin n → Prop) [DecidablePred S] {d : Fin n → k} {P g κ κ' : Matrix (Fin n) (Fin n) k}
    (hP : P = diagonal fun i => if S i then 1 else 0) (hg : IsUnit g.det) (h : IsUnit κ.det) (h' : IsUnit κ'.det)
    (z : ∀ i j, κ' i j = 0 → κ i j = 0) (e : P * g * κ = κ' * diagonal d) :
    IsUnit ((P * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have a : ∀ i, ¬ S i → ∀ j, (κ * diagonal d⁻¹ * κ'⁻¹ : Matrix _ _ k) i j = 0 := fun i s j => (mul_apply ..).trans <| Finset.sum_eq_zero fun c _ => by
    have := congrFun₂ e i c
    rw [mul_assoc, hP, diagonal_mul, ite_eq_right s, zero_mul, mul_diagonal, eq_comm, mul_eq_zero] at this
    rw [mul_diagonal]
    rcases this with t | t
    · rw [z _ _ t, zero_mul, zero_mul]
    · rw [Pi.inv_apply, t, _root_.inv_zero, mul_zero, zero_mul]
  have b : P * g * (κ * diagonal d⁻¹ * κ'⁻¹) * P = P := by
    have : diagonal d * diagonal d⁻¹ * diagonal d = diagonal d := by
      simp only [diagonal_mul_diagonal]; congr; ext i; exact mul_inv_mul_cancel _
    rw [← mul_nonsing_inv_cancel_right (g * κ) (_ * P) (det_mul g κ ▸ hg.mul h), mul_assoc _ P, ← mul_assoc P, ← mul_assoc (P * g),
      ← mul_assoc (P * g), e, mul_assoc _ κ'⁻¹, nonsing_inv_mul_cancel_left _ _ h', mul_assoc κ', mul_assoc κ', this, ← e, mul_assoc P,
      mul_nonsing_inv_cancel_right _ _ (det_mul g κ ▸ hg.mul h)]
  refine isUnit_det_of_right_inverse (B := (κ * diagonal d⁻¹ * κ'⁻¹).submatrix (fun i : {i // S i} => i.1) fun i => i.1) (Matrix.ext fun i j => ?_)
  have c := congrFun₂ b i j
  generalize κ * diagonal d⁻¹ * κ'⁻¹ = M at a c
  generalize P * g = G at c
  rw [hP, mul_diagonal, ite_eq_left j.2, mul_one, mul_apply, ← Fintype.sum_subtype_add_sum_subtype S,
    Finset.sum_eq_zero (f := fun i : {i // ¬ S i} => _) fun b _ => by rw [a _ b.2, mul_zero], add_zero] at c
  refine c.trans ?_
  by_cases q : i = j
  · subst q; simp [i.2]
  · rw [one_apply_ne q, diagonal_apply_ne _ (Subtype.val_injective.ne q)]
theorem isUnitGtDet_2 {W K : Type} [CommRing W] [IsLocalRing W] [CommRing K] {ι : W →+* K} (hι : Function.Injective ι) (σ : W →+* W) {n : ℕ}
    (S : Fin n → Prop) [DecidablePred S] {u : Fin n → W} {d : Fin n → K} {g κ : Matrix (Fin n) (Fin n) W} (u1 : ∀ i, S i → u i = 1)
    (u0 : ∀ i, ¬ S i → ¬ IsUnit (u i)) (hg : IsUnit g.det) (h : IsUnit κ.det)
    (e : (diagonal u * g * κ).map ι = (κ.map σ).map ι * diagonal d) :
    IsUnit ((diagonal u * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have h' : IsUnit (κ.map σ).det := σ.map_det κ ▸ h.map σ
  have D : ((κ.map σ)⁻¹ * (diagonal u * g * κ)).IsDiag := fun i j q => hι (by
    rw [← map_apply (f := ι), Matrix.map_mul, e, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ h', Matrix.map_one _ (map_zero ι) (map_one ι),
      one_mul, diagonal_apply_ne _ q, map_zero])
  let ρ := IsLocalRing.residue W
  have E := congrArg (·.map ρ) (mul_nonsing_inv_cancel_left _ (diagonal u * g * κ) h').symm
  rw [← D.diagonal_diag] at E
  simp only [Matrix.map_mul, diagonal_map (map_zero ρ)] at E
  refine isUnit_of_map_unit ρ _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, diagonal_map (map_zero ρ)]
  refine mvPolynomialDistinct_4 S (congrArg _ (funext fun i => ?_)) (ρ.map_det g ▸ hg.map ρ) (ρ.map_det κ ▸ h.map ρ) (ρ.map_det (κ.map σ) ▸ h'.map ρ) (fun i j z => ?_) E
  · split_ifs with s
    · rw [u1 i s, map_one]
    · exact (IsLocalRing.residue_eq_zero_iff _).2 (u0 i s)
  · exact (IsLocalRing.residue_eq_zero_iff _).2 fun t => (IsLocalRing.residue_eq_zero_iff _).1 z (t.map σ)

theorem mulMembership {G P : Type} [Group G] [Group P] (c : G →* P) (e0 e1 : P →* G) (h0 : ∀ x, e0 (c x) = x) (h1 : ∀ x, e1 (c x) = x)
    (K T : Subgroup G) (L : Subgroup P) (toXInProof : ∀ x ∈ K, c x ∈ L) (eL : ∀ x ∈ L, e1 x ∈ K) (σ : G →* G) (submoduleMatrix_6 : ∀ x, σ x ∈ K ↔ x ∈ K)
    (hTMembership : ∀ x ∈ T, σ x ∈ T) {μ ν μ' η g g' k₁ k₂ k₀ k j : G} {U V : P} (s : σ μ = μ ∧ σ ν = ν ∧ σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : g ∈ K ∧ k₁ ∈ K ∧ k₂ ∈ K) (m₀ : k₀ ∈ K ∧ ν⁻¹ * k₀ * ν ∈ K) (mk : k ∈ K ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ K)
    (measurableGtMvPolynomial : j ∈ K ∧ ν⁻¹ * j * ν ∈ K) (mU : U ∈ L ∧ (c ν)⁻¹ * U * c ν ∈ L) (rangeIff_2 : V ∈ L ∧ (c (ν * μ'))⁻¹ * V * c (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ e1 U ∈ T ∧ e1 V ∈ T) (subalgebraInProof_4 : η = k₁ * ν * k₂) (E1Impl : η⁻¹ * (g⁻¹ * μ) * σ η = g'⁻¹ * μ)
    (E2 : k₁⁻¹ * (g⁻¹ * μ) * σ k₁ = k₀ * σ k * μ' * σ j) (U0Impl : e0 U = (j * k₀)⁻¹) (valueEqZero_27 : e0 V = k) :
    ∃ α ∈ L, ∃ β ∈ L, ∃ α' ∈ L, ∃ β' ∈ L, e0 α = 1 ∧ e0 β = 1 ∧ α' = (c η)⁻¹ * α * c η ∧ β' = (c (μ * η))⁻¹ * β * c (μ * η) ∧
      (∃ a b, α = c a * U * c b) ∧ (∃ a b, β = c a * V * c b) ∧ (∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * ((σ (e1 β))⁻¹ * g * e1 α) * κ = σ κ * D) ∧
      ∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * (g' * e1 α' * (e1 β')⁻¹) * κ = σ κ * D := by
  obtain ⟨s1, s2, s3Impl⟩ := s
  have eg : g = μ * σ k₁ * (k₀ * σ k * μ' * σ j)⁻¹ * k₁⁻¹ := by rw [← E2]; group
  have hSubEqGam : g' = μ * (η⁻¹ * (g⁻¹ * μ) * σ η)⁻¹ := by rw [E1Impl]; group
  have y : μ * k₁ * j⁻¹ * μ'⁻¹ ∈ K := (submoduleMatrix_6 _).1 (by
    convert mul_mem (mul_mem (mul_mem m.1 m.2.1) m₀.1) ((submoduleMatrix_6 k).2 mk.1) using 1
    simp only [map_mul, map_inv, s1, s3Impl, eg]; group)
  have b' : (c (μ * η))⁻¹ * (c (μ * k₁ * j⁻¹ * μ'⁻¹ * k⁻¹) * V * c (μ * k₁ * j⁻¹ * μ'⁻¹)⁻¹) * c (μ * η) ∈ L := by
    convert mul_mem (mul_mem (toXInProof _ (mul_mem (inv_mem (mul_mem measurableGtMvPolynomial.2 m.2.2)) (inv_mem mk.2))) rangeIff_2.2) (toXInProof _ (mul_mem measurableGtMvPolynomial.2 m.2.2)) using 1
    simp only [← cm, subalgebraInProof_4, map_mul, map_inv]; group
  have D := mul_mem (mul_mem (inv_mem t.2.1) (inv_mem (hTMembership _ t.2.2.2))) t.2.2.1
  refine ⟨c (k₁ * k₀) * U * c (j * k₁⁻¹), mul_mem (mul_mem (toXInProof _ (mul_mem m.2.1 m₀.1)) mU.1) (toXInProof _ (mul_mem measurableGtMvPolynomial.1 (inv_mem m.2.1))), _,
    mul_mem (mul_mem (toXInProof _ (mul_mem y (inv_mem mk.1))) rangeIff_2.1) (toXInProof _ (inv_mem y)), _, ?_, _, b', ?_, ?_, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, mul_mem m.2.1 (inv_mem measurableGtMvPolynomial.1), _, D, ?_⟩, _, mul_mem (eL _ b') (inv_mem (mul_mem measurableGtMvPolynomial.2 m.2.2)), _,
    mul_mem (mul_mem (inv_mem t.1) D) t.1, ?_⟩
  · convert mul_mem (mul_mem (toXInProof _ (mul_mem (inv_mem m.2.2) m₀.2)) mU.2) (toXInProof _ (mul_mem measurableGtMvPolynomial.2 m.2.2)) using 1
    simp only [subalgebraInProof_4, map_mul, map_inv]; group
  · simp only [map_mul, map_inv, h0, U0Impl]; group
  · simp only [map_mul, map_inv, h0, valueEqZero_27]; group
  · simp only [map_mul, map_inv, h1, s1, s3Impl, eg]; group
  · simp only [map_mul, map_inv, h1, s1, s2, s3Impl, hSubEqGam, eg, subalgebraInProof_4]; group

section Core
open Polynomial
variable {n : ℕ} {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
abbrev IntermediateFieldBaseSubmoduleSum (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def mulNotMemNonunits (f : R →+* S) : (IntermediateFieldBaseSubmoduleSum n R)ˣ →* (IntermediateFieldBaseSubmoduleSum n S)ˣ := Units.map f.mapMatrix.toMonoidHom
theorem matrixRingHomEq (f : R →+* S) (x : (IntermediateFieldBaseSubmoduleSum n R)ˣ) : (mulNotMemNonunits f x).1 = x.1.map f := rfl
theorem ofRealIdentity_4 {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : IntermediateFieldBaseSubmoduleSum n R) :
    (x.map f).map g = (x.map f').map g' := Matrix.ext fun i j => RingHom.congr_fun e (x i j)
theorem unitsEvalRingHomEq {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : (IntermediateFieldBaseSubmoduleSum n R)ˣ) :
    mulNotMemNonunits g (mulNotMemNonunits f x) = mulNotMemNonunits g' (mulNotMemNonunits f' x) := Units.ext (ofRealIdentity_4 e x.1)
theorem evalRingHomEqX (a : R) (x : (IntermediateFieldBaseSubmoduleSum n R)ˣ) : mulNotMemNonunits (evalRingHom a) (mulNotMemNonunits C x) = x := Units.ext (Matrix.ext fun _ _ => eval_C)
theorem evalRingHomIdentity_4 (ι : R →+* S) (a : R) : (evalRingHom (ι a)).comp (mapRingHom ι) = ι.comp (evalRingHom a) :=
  Polynomial.ringHom_ext (by simp) (by simp)
theorem sumIdentity_106 (f : R →+* S) (a : R) (x : IntermediateFieldBaseSubmoduleSum n R) : (a • x).map f = f a • x.map f := Matrix.ext fun _ _ => map_mul f _ _
def matrixInProof_3 (d : ℕ) (x : IntermediateFieldBaseSubmoduleSum n R[X]) : Prop := ∀ i j, (x i j).natDegree ≤ d
theorem matrixInProof_3.ringHomEqSupport {d} {x : IntermediateFieldBaseSubmoduleSum n R[X]} (a : matrixInProof_3 d x) (i j) : matrixInProof_16 d (x.map (jjImpl R) i j) := matrixIffNatDegree_2.2 (a i j)
theorem matrixInProof_3.mul {d d'} {x y : IntermediateFieldBaseSubmoduleSum n R[X]} (a : matrixInProof_3 d x) (b : matrixInProof_3 d' y) : matrixInProof_3 (d + d') (x * y) := fun i j =>
  matrixIffNatDegree_2.1 (congrFun₂ (Matrix.map_mul (L := x) (M := y) (f := jjImpl R)) i j ▸ totalDegreeLeC a.ringHomEqSupport b.ringHomEqSupport i j :)
theorem matrixInProof_753 (x : IntermediateFieldBaseSubmoduleSum n R) : matrixInProof_3 0 (x.map C) := fun _ _ => (natDegree_C _).le
theorem matrixInProof_3.comapIdentity {d} {x : (IntermediateFieldBaseSubmoduleSum n R[X])ˣ} (h : matrixInProof_3 d x.1) (a b : (IntermediateFieldBaseSubmoduleSum n R)ˣ) : matrixInProof_3 d (mulNotMemNonunits C a * x * mulNotMemNonunits C b).1 := by
  simpa [matrixRingHomEq] using ((matrixInProof_753 a.1).mul h).mul (matrixInProof_753 b.1)
theorem matrixInProof_3.fderivIdentity [IsDomain R] {d} {x : (IntermediateFieldBaseSubmoduleSum n R[X])ˣ} (h : matrixInProof_3 d x.1) : matrixInProof_3 (n * d) x⁻¹.1 := fun i j => by
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 (isUnits_det_units x).ringInverse
  rw [coe_units_inv, inv_def, Matrix.smul_apply, ← e]
  exact (natDegree_C_mul_le _ _).trans (matrixIffNatDegree_2.1 (congrFun₂ ((jjImpl R).map_adjugate x.1) i j ▸ matrixAdjugate h.ringHomEqSupport i j :))
theorem matrixInProof_3.subringLinearMap {ι : R →+* S} (hι : Function.Injective ι) {d} {x : (IntermediateFieldBaseSubmoduleSum n R[X])ˣ} (h : matrixInProof_3 d (mulNotMemNonunits (mapRingHom ι) x).1) : matrixInProof_3 d x.1 :=
  fun i j => (natDegree_map_eq_of_injective hι _).ge.trans (h i j)

variable {W K : Type} [CommRing W] [Field K] {ι : W →+* K} (hι : Function.Injective ι)
include hι
theorem singleEqComapIdentity {a : (IntermediateFieldBaseSubmoduleSum n W[X])ˣ} (h : mulNotMemNonunits (evalRingHom 0) (mulNotMemNonunits (mapRingHom ι) a) = 1) :
    (a.1.map (jjImpl W)).map MvPowerSeries.constantCoeff = 1 := Matrix.map_injective hι (by
  have := congrArg Units.val ((unitsEvalRingHomEq (evalRingHomIdentity_4 ι 0) a).symm.trans (map_zero ι ▸ h))
  rw [← mvPowerSeriesEqEvalRingHom] at this
  exact this.trans (Matrix.map_one _ (map_zero ι) (map_one ι)).symm)
theorem valuationIdentity_10 {a a' : (IntermediateFieldBaseSubmoduleSum n W[X])ˣ} {ξ : (IntermediateFieldBaseSubmoduleSum n K)ˣ} {x : IntermediateFieldBaseSubmoduleSum n W} {s : K} (e : x.map ι = s • ξ⁻¹.1)
    (h : mulNotMemNonunits (mapRingHom ι) a' = (mulNotMemNonunits C ξ)⁻¹ * mulNotMemNonunits (mapRingHom ι) a * mulNotMemNonunits C ξ) :
    a'.1.map (jjImpl W) * x.map MvPowerSeries.C = x.map MvPowerSeries.C * a.1.map (jjImpl W) := by
  have : a'.1 * x.map C = x.map C * a.1 := Matrix.map_injective (f := mapRingHom ι) (Polynomial.map_injective ι hι) (by
    have h := congrArg Units.val (mul_inv_eq_iff_eq_mul.2 h)
    rw [← map_inv] at h
    simp only [Matrix.map_mul]
    rw [ofRealIdentity_4 (f' := ι) (g' := C) (RingHom.ext fun _ => map_C ι), e, sumIdentity_106, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ h)
  simpa only [Matrix.map_mul, Matrix.map_map, Function.comp_def, mvPowerSeriesIdentity_35] using congrArg (·.map (jjImpl W)) this
variable [IsLocalRing W] {σ₀ : W →+* W} {σ : K →+* K} (hσ : σ.comp ι = ι.comp σ₀) {p : ℕ} (hp : ¬ IsUnit (p : W))
  (Q : Fin n → Prop) [DecidablePred Q] {u : Fin n → W} (u1 : ∀ i, Q i → u i = 1) (u0 : ∀ i, ¬ Q i → ¬ IsUnit (u i))
  {μ : (IntermediateFieldBaseSubmoduleSum n K)ˣ} (hμ : (diagonal u).map ι = (p : K) • μ⁻¹.1)
include hσ hp u1 u0 hμ
theorem mvPowerSeriesDvdDiagonal {x : (IntermediateFieldBaseSubmoduleSum n W[X])ˣ} {κ : (IntermediateFieldBaseSubmoduleSum n W)ˣ} {D : (IntermediateFieldBaseSubmoduleSum n K)ˣ} (hD : ∃ d, D.1 = diagonal d)
    (e : μ⁻¹ * mulNotMemNonunits ι (mulNotMemNonunits (evalRingHom 1) x) * mulNotMemNonunits ι κ = mulNotMemNonunits σ (mulNotMemNonunits ι κ) * D) : ¬ (p : MvPowerSeries (Fin 1) W) ∣
      (((diagonal u).map MvPowerSeries.C * x.1.map (jjImpl W) : IntermediateFieldBaseSubmoduleSum n _).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det := fun h => by
  obtain ⟨d, hD⟩ := hD
  refine hp (isUnit_of_dvd_unit ?_ (isUnitGtDet_2 hι σ₀ Q (d := (p : K) • d) u1 u0 (isUnits_det_units (mulNotMemNonunits (evalRingHom 1) x)) (isUnits_det_units κ) ?_))
  · have := aDvdEval (a := (p : W)) (q := (((diagonal u).map C * x.1).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) (by
      simpa only [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, Matrix.map_map, Function.comp_def,
        mvPowerSeriesIdentity_35] using h)
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul] at this
    convert this using 4
    exacts [Matrix.ext fun _ _ => eval_C.symm, rfl]
  · rw [Matrix.map_mul, Matrix.map_mul, hμ, diagonal_smul, ← hD, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← ofRealIdentity_4 hσ]
    exact congrArg (fun z : (IntermediateFieldBaseSubmoduleSum n K)ˣ => (p : K) • z.1) e
theorem sMemEval {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (hφ : φ.comp (jjImpl W) = (jjImpl W).comp (psImpl p σ₀))
    (𝒜 : IntermediateFieldBaseSubmoduleSum n (MvPowerSeries (Fin 1) W) → Prop) (𝒦 T : Subgroup (IntermediateFieldBaseSubmoduleSum n K)ˣ) (L : Subgroup (IntermediateFieldBaseSubmoduleSum n K[X])ˣ)
    (hXIdentity_3 : ∀ x ∈ 𝒦, ∃ y, mulNotMemNonunits ι y = x) (lL : ∀ x ∈ L, ∃ y, 𝒜 (y.1.map (jjImpl W)) ∧ mulNotMemNonunits (mapRingHom ι) y = x) (locInProof_64 : ∀ x ∈ T, ∃ d, x.1 = diagonal d)
    (toXInProof : ∀ x ∈ 𝒦, mulNotMemNonunits C x ∈ L) (eL : ∀ x ∈ L, mulNotMemNonunits (evalRingHom 1) x ∈ 𝒦) (submoduleMatrix_6 : ∀ x, mulNotMemNonunits σ x ∈ 𝒦 ↔ x ∈ 𝒦) (hTMembership : ∀ x ∈ T, mulNotMemNonunits σ x ∈ T)
    {ν μ' η k₁ k₂ k₀ k j : (IntermediateFieldBaseSubmoduleSum n K)ˣ} {g g' : (IntermediateFieldBaseSubmoduleSum n W)ˣ} {U V : (IntermediateFieldBaseSubmoduleSum n K[X])ˣ} {γ : IntermediateFieldBaseSubmoduleSum n W} {z : K} {c : ℕ} (hγ : γ.map ι = z • η⁻¹.1)
    (s : mulNotMemNonunits σ μ = μ ∧ mulNotMemNonunits σ ν = ν ∧ mulNotMemNonunits σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : mulNotMemNonunits ι g ∈ 𝒦 ∧ k₁ ∈ 𝒦 ∧ k₂ ∈ 𝒦) (m₀ : k₀ ∈ 𝒦 ∧ ν⁻¹ * k₀ * ν ∈ 𝒦) (mk : k ∈ 𝒦 ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ 𝒦)
    (measurableGtMvPolynomial : j ∈ 𝒦 ∧ ν⁻¹ * j * ν ∈ 𝒦) (mU : U ∈ L ∧ (mulNotMemNonunits C ν)⁻¹ * U * mulNotMemNonunits C ν ∈ L) (rangeIff_2 : V ∈ L ∧ (mulNotMemNonunits C (ν * μ'))⁻¹ * V * mulNotMemNonunits C (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ mulNotMemNonunits (evalRingHom 1) U ∈ T ∧ mulNotMemNonunits (evalRingHom 1) V ∈ T) (subalgebraInProof_4 : η = k₁ * ν * k₂)
    (E1Impl : η⁻¹ * ((mulNotMemNonunits ι g)⁻¹ * μ) * mulNotMemNonunits σ η = (mulNotMemNonunits ι g')⁻¹ * μ) (E2 : k₁⁻¹ * ((mulNotMemNonunits ι g)⁻¹ * μ) * mulNotMemNonunits σ k₁ = k₀ * mulNotMemNonunits σ k * μ' * mulNotMemNonunits σ j)
    (U0Impl : mulNotMemNonunits (evalRingHom 0) U = (j * k₀)⁻¹) (valueEqZero_27 : mulNotMemNonunits (evalRingHom 0) V = k) (logDetGt : matrixInProof_3 c U.1) (mvPolynomialInProof_44 : matrixInProof_3 c V.1)
    {Δ : IntermediateFieldBaseSubmoduleSum n (MvPowerSeries (Fin 1) W)} (hΔ : (diagonal u).map MvPowerSeries.C = Δ) :
    ∃ α α' β β' G G' : IntermediateFieldBaseSubmoduleSum n (MvPowerSeries (Fin 1) W), (∀ x ∈ ({α, α', β, β'} : Set _), 𝒜 x ∧ x.map MvPowerSeries.constantCoeff = 1) ∧
      α' * γ.map MvPowerSeries.C = γ.map MvPowerSeries.C * α ∧ β' * (γ.map MvPowerSeries.C * Δ) = γ.map MvPowerSeries.C * Δ * β ∧
      G = Δ * ((β.map φ)⁻¹ * g.1.map MvPowerSeries.C * α) ∧ G' * β' = (diagonal u * g'.1).map MvPowerSeries.C * α' ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G'.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (∀ i j, matrixInProof_16 (n * c * p + c) (G i j)) ∧ ∀ i j, matrixInProof_16 c ((β' * γ.map MvPowerSeries.C : IntermediateFieldBaseSubmoduleSum n _) i j) := by
  obtain ⟨α, a1, β, b1Impl, α', a2, β', b2Impl, a3, b3Impl, a4Impl, b4Impl, ⟨x1, x2Impl, ackBound_2⟩, ⟨y1Impl, y2, pointSubmoduleLePow⟩, ⟨κ, k1Impl, D, d1, h1⟩, κ', k2Impl, D', d2, h2⟩ :=
    mulMembership (mulNotMemNonunits C) _ _ (evalRingHomEqX 0) (evalRingHomEqX 1) 𝒦 T L toXInProof eL (mulNotMemNonunits σ) submoduleMatrix_6 hTMembership s cm m m₀ mk measurableGtMvPolynomial mU rangeIff_2 t subalgebraInProof_4 E1Impl E2 U0Impl valueEqZero_27
  obtain ⟨α, ackBound_3, rfl⟩ := lL _ a1
  obtain ⟨β, phiInProof_2, rfl⟩ := lL _ b1Impl
  obtain ⟨α', a7, rfl⟩ := lL _ a2
  obtain ⟨β', aclInProof, rfl⟩ := lL _ b2Impl
  obtain ⟨κ, rfl⟩ := hXIdentity_3 _ k1Impl
  obtain ⟨κ', rfl⟩ := hXIdentity_3 _ k2Impl
  subst hΔ
  have q : ∀ x : (IntermediateFieldBaseSubmoduleSum n W[X])ˣ, mulNotMemNonunits (evalRingHom 1) (mulNotMemNonunits (mapRingHom ι) x) = mulNotMemNonunits ι (mulNotMemNonunits (evalRingHom 1) x) := map_one ι ▸ unitsEvalRingHomEq (evalRingHomIdentity_4 ι 1)
  have r : ∀ x : IntermediateFieldBaseSubmoduleSum n W, (x.map C).map (jjImpl W) = x.map MvPowerSeries.C := fun _ => Matrix.ext fun _ _ => mvPowerSeriesIdentity_35 _
  have phiInProof := (pointSubmoduleLePow ▸ mvPolynomialInProof_44.comapIdentity y1Impl y2 :)
  refine ⟨α.1.map (jjImpl W), α'.1.map (jjImpl W), β.1.map (jjImpl W), β'.1.map (jjImpl W), _, _, ?_, valuationIdentity_10 hι hγ a4Impl, ?_, ?_, ?_,
    mvPowerSeriesDvdDiagonal hι hσ hp Q u1 u0 hμ (x := (mulNotMemNonunits (psImpl p σ₀) β)⁻¹ * mulNotMemNonunits C g * α) (κ := κ) (locInProof_64 _ d1) ?_,
    mvPowerSeriesDvdDiagonal hι hσ hp Q u1 u0 hμ (x := mulNotMemNonunits C g' * α' * β'⁻¹) (κ := κ') (locInProof_64 _ d2) ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨ackBound_3, singleEqComapIdentity hι a3⟩, ⟨a7, singleEqComapIdentity hι (by simp [a4Impl, a3])⟩, ⟨phiInProof_2, singleEqComapIdentity hι b3Impl⟩, ⟨aclInProof, singleEqComapIdentity hι (by simp [b4Impl, b3Impl])⟩]
  · rw [← Matrix.map_mul]
    exact valuationIdentity_10 hι (s := z * p) (by rw [Matrix.map_mul, hγ, hμ, smul_mul_smul_comm, _root_.mul_inv_rev, Units.val_mul]) b4Impl
  · rw [ofRealIdentity_4 hφ, ← r g, ← matrixRingHomEq, ← matrixRingHomEq, ← matrixRingHomEq, ← coe_units_inv, map_mul, map_mul, map_inv]; rfl
  · rw [mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, Matrix.map_mul, matrixRingHomEq, r, Matrix.map_mul, mul_assoc]
  · simpa only [map_mul, map_inv, evalRingHomEqX, q, unitsEvalRingHomEq (evalRingHomIdentity_2 p σ₀), unitsEvalRingHomEq hσ] using h1
  · simpa only [map_mul, map_inv, evalRingHomEqX, q] using h2
  · rw [← r, ← Matrix.map_mul, ← map_inv]
    have := (matrixInProof_753 (diagonal u)).mul ((matrixInProof_3.mul (x := (mulNotMemNonunits (psImpl p σ₀) β⁻¹).1) (fun i j => (natDegreeBound_41 p σ₀ _).trans
      (Nat.mul_le_mul_right p (matrixInProof_3.subringLinearMap hι (map_inv (mulNotMemNonunits (mapRingHom ι)) β ▸ phiInProof.fderivIdentity) i j))) (matrixInProof_753 g.1)).mul (matrixInProof_3.subringLinearMap hι (ackBound_2 ▸ logDetGt.comapIdentity x1 x2Impl)))
    rw [zero_add] at this
    exact this.ringHomEqSupport
  · rw [← r, ← Matrix.map_mul]
    exact ((matrixInProof_3.subringLinearMap hι (by rw [b4Impl, ← map_inv]; exact phiInProof.comapIdentity _ _)).mul (matrixInProof_753 γ)).ringHomEqSupport
end Core

section MatrixMvPolynomialCondition_2
variable {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) {n : ℕ}
theorem val {p : ℕ} (sat : ∀ a, (p : O) ∣ ι a → (p : S) ∣ a) (r : IsRegular (p : O)) (hp : ¬ IsUnit (p : O)) {δ : S} {k : ℕ}
    (h : ι δ ∣ p ^ k) : ∃ (a : ℕ) (s : S), δ = p ^ a * s ∧ ¬ (p : S) ∣ s ∧ ∀ y, ι δ * (p * y) ∈ ι.range → ι s * y ∈ ι.range := by
  classical
  have q : ∀ (a : ℕ) (y : O), p ^ a * y ∈ ι.range → y ∈ ι.range := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rintro y ⟨v, e⟩
      rw [pow_succ', mul_assoc] at e
      obtain ⟨v, rfl⟩ := sat v ⟨_, e⟩
      exact ih y ⟨v, r.left (by simpa using e)⟩
  have ex : ∃ a, ¬ (p : S) ^ (a + 1) ∣ δ := ⟨k, fun e => hp (isUnit_of_dvd_one (by
    obtain ⟨v, e⟩ := (map_dvd ι e).trans h
    exact ⟨v, (r.pow k).left (by simpa [pow_succ, mul_assoc] using e)⟩))⟩
  obtain ⟨s, e⟩ : (p : S) ^ Nat.find ex ∣ δ := by
    rcases h : Nat.find ex with _ | a
    · simp
    · exact not_not.1 (Nat.find_min ex (by omega))
  refine ⟨_, s, e, fun t => Nat.find_spec ex (by rw [pow_succ]; exact (mul_dvd_mul_left _ t).trans e.symm.dvd), fun y t => q (Nat.find ex + 1) _ ?_⟩
  generalize Nat.find ex = a at e
  convert t using 1
  rw [e, map_mul, map_pow, map_natCast]; ring
theorem detEqUpdate {P A : Matrix (Fin n) (Fin n) S} {h : Fin n → S} {P' E f : Matrix (Fin n) (Fin n) O} {z : Fin n → O} {d : O} (hP : P.map ι = P')
    (PP : P' * P' = P') (IsAlgebraicSubringCondition_2 : E * P' = P') (optionInProof_2 : E *ᵥ (ι ∘ h) = ι ∘ h + -z) (MatrixRootCondition : P' *ᵥ z = z) (polynomialMvPolynomial_6 : P' *ᵥ (ι ∘ h) = 0)
    (k : P' * (A.map ι * E) * P' = P' * (A.map ι * E)) (kf : A.map ι * E * f = d • 1) :
    ι (P * A * P + (1 - P)).det ∣ d ^ n ∧ ∀ i, ι (P * A * P + (1 - P)).det * z i ∈ ι.range := by
  have k' : P' * A.map ι * P' = P' * (A.map ι * E) := by rw [← k, ← mul_assoc, mul_assoc _ E, IsAlgebraicSubringCondition_2]
  have c : (P * A * P + (1 - P)).map ι = P' * A.map ι * P' + (1 - P') := by
    rw [← hP]; simp only [← RingHom.mapMatrix_apply, map_add, map_sub, map_mul, map_one]
  constructor
  · refine ⟨(P' * f * P' + d • (1 - P')).det, ?_⟩
    rw [RingHom.map_det, ← det_mul, RingHom.mapMatrix_apply, c, show d ^ n = (d • (1 : Matrix (Fin n) (Fin n) O)).det by simp]
    congr
    simp only [add_mul, mul_add, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, PP, mul_assoc _ P' P']
    rw [k', mul_assoc P', kf]
    simp [smul_sub, PP]
  · intro i
    have e : (P * A * P + (1 - P)).map ι *ᵥ z = (P * A).map ι *ᵥ (ι ∘ h) := by
      have := congrArg (· *ᵥ (ι ∘ h)) k
      simp only [← mulVec_mulVec, polynomialMvPolynomial_6, optionInProof_2, mulVec_zero, mulVec_add, mulVec_neg] at this
      rw [c, Matrix.map_mul, hP]
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, MatrixRootCondition, one_mulVec, sub_self, add_zero]
      exact (add_neg_eq_zero.1 this.symm).symm
    generalize P * A * P + (1 - P) = B at e
    refine ⟨((B.adjugate * (P * A)) *ᵥ h) i, ?_⟩
    rw [ι.map_mulVec, Matrix.map_mul, ← mulVec_mulVec, ← e, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, sumIdentity_106,
      Matrix.map_one _ (map_zero ι) (map_one ι), smul_mulVec, one_mulVec]
    rfl
end MatrixMvPolynomialCondition_2

section GroundNumberFieldCondition_2
variable {W : Type} [CommRing W] {n p : ℕ}
theorem isUnitInProof_30 {I : Ideal W} (m : I.IsMaximal) (j : I ≤ Ideal.jacobson ⊥) {a : W} (h : a ∉ I) : IsUnit a := by
  obtain ⟨y, i, b, e⟩ := m.exists_inv h
  exact isUnit_of_mul_isUnit_right (x := y) (by convert Ideal.mem_jacobson_bot.1 (j b) (-1) using 1; linear_combination e)
theorem detIdentity_25 {d : ℕ} (P : IntermediateFieldBaseSubmoduleSum n W) {P' A : IntermediateFieldBaseSubmoduleSum n (MvPowerSeries (Fin 1) W)} (e : P.map MvPowerSeries.C = P') (h : ∀ i j, matrixInProof_16 d (A i j)) :
    matrixInProof_16 (n * d) (P' * A * P' + (1 - P')).det := detLeMul fun i j => by
  have a : ∀ i j, matrixInProof_16 0 (P' i j) := fun i j => e ▸ mvPolynomialLeC _
  have b : 1 - P' = (1 - P).map MvPowerSeries.C := by rw [← e]; simp only [← RingHom.mapMatrix_apply, map_sub, map_one]
  exact ((totalDegreeLeC (totalDegreeLeC a h) a i j).mono (by omega)).add (b ▸ mvPolynomialLeC _)
theorem curBound (r : IsRegular (p : W)) {D a j : ℕ} {s : MvPowerSeries (Fin 1) W} (h : matrixInProof_16 D ((p : MvPowerSeries (Fin 1) W) ^ a * s))
    (k : ¬ (p : W) ∣ MvPowerSeries.coeff (Finsupp.single 0 j) s) : j ≤ D := not_lt.1 fun c => k (by
  have := botIffIntermediateField.1 h (Finsupp.single 0 j) (by simpa using c)
  rw [← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul, (r.pow a).left.mul_left_eq_zero_iff] at this
  exact this ▸ dvd_zero _)
theorem matrixInProof_497 {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (e : φ.comp (jjImpl W) = (jjImpl W).comp (psImpl p σ)) (h : 2 ≤ p)
    {c : ℕ} {G Γ : IntermediateFieldBaseSubmoduleSum n (MvPowerSeries (Fin 1) W)} (I : ℕ → IntermediateFieldBaseSubmoduleSum n (MvPowerSeries (Fin 1) W)) (h0 : I 0 = 1) (hs : ∀ N, I (N + 1) = (I N).map φ * G)
    (a : ∀ i j, matrixInProof_16 (c * p) (G i j)) (b : ∀ i j, matrixInProof_16 c (Γ i j)) (N : ℕ) (i j) : matrixInProof_16 (3 * c * p ^ N) ((Γ.map (φ ^ N :) * I N : IntermediateFieldBaseSubmoduleSum n _) i j) := by
  obtain ⟨D, d, t⟩ : ∃ D, D + 2 * c ≤ 2 * c * p ^ N ∧ ∀ i j, matrixInProof_16 D (I N i j) := by
    induction N with
    | zero => exact ⟨0, by simp, fun i j => by
        rw [h0, ← Matrix.map_one _ (map_zero MvPowerSeries.C) (map_one MvPowerSeries.C)]; exact mvPolynomialLeC _⟩
    | succ N ih =>
      obtain ⟨D, d, t⟩ := ih
      exact ⟨D * p + c * p, by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right p d, Nat.mul_le_mul_left c h],
        hs N ▸ totalDegreeLeC (fun i j => by simpa using (t i j).finrankIdentity e 1) a⟩
  exact (totalDegreeLeC (M := Γ.map (φ ^ N :)) (fun i j => (b i j).finrankIdentity e N) t i j).mono (by nlinarith)
theorem powIdentity_358 {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) :
    (ψ ^ N).comp τ = τ.comp (φ ^ N) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih, RingHom.comp_assoc]
theorem matrixDvdDelta {M M' : IntermediateFieldBaseSubmoduleSum n W} {k : ℕ} (e : M * M' = (p : W) ^ k • 1) : M.det ^ n ∣ (p : W) ^ (k * n * n) := by
  rw [pow_mul, pow_mul]
  exact pow_dvd_pow_of_dvd ⟨M'.det, by rw [← det_mul, e]; simp⟩ n
theorem isUnitFactorial_2 [IsLocalRing W] (hp : p.Prime) (h : ¬ IsUnit (p : W)) {c : ℕ} (hc : c < p) : IsUnit (c.factorial : W) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt hc)).map (Int.castRingHom W)
  refine isUnit_of_mul_isUnit_right (x := b) ?_
  simpa using (IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun t => h (by simpa using isUnit_of_mul_isUnit_right t)
end GroundNumberFieldCondition_2

end PureShimura.PadicFrobenius.hInlGt
