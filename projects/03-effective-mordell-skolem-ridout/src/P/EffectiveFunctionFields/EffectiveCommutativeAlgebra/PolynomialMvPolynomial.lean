module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype Matrix
open scoped Nat

section MatrixMvPolynomialCondition_2
variable {R C : Type} [Fintype R] [Fintype C]

theorem cardBound_285 {ι : Type} [Fintype ι] (u v : ι → ℤ) {X Y : ℤ} (hu : ∀ i, |u i| ≤ X)
    (hvImpl : ∀ i, |v i| ≤ Y) : |u ⬝ᵥ v| ≤ card ι * (X * Y) := by
  calc |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, X * Y := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hu i) (hvImpl i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
    _ = card ι * (X * Y) := by simp [Finset.card_univ]

theorem natAbsDistinct (M : Matrix R C ℤ) (c : R → ℤ) {r n B : ℕ} (hr : card R ≤ r) (hn : card C ≤ n)
    (hM : ∀ i j, (M i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B)
    (aevalElim_16 : ∃ v : C → ℚ, M.map (Int.castRingHom ℚ) *ᵥ v = Int.castRingHom ℚ ∘ c) :
    ∃ (N : ℕ) (w : C → ℤ), 0 < N ∧ N ≤ n ! * (r * B * B + 1) ^ n ∧
      (∀ j, (w j).natAbs ≤ n * (n * (n ! * (r * B * B + 1) ^ n * (r * B * B + 1)))) ∧
      M *ᵥ w = (N : ℤ) • c := by
  classical
  obtain ⟨v, hvImpl⟩ := aevalElim_16
  set f := Int.castRingHom ℚ with hf
  let col : C → R → ℚ := fun j i => f (M i j)
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' ℚ col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : card κ ≤ n := (Fintype.card_le_of_injective a ha).trans hn
  let Q : Matrix C κ ℤ := Matrix.of fun j s => if a s = j then 1 else 0
  let P : Matrix R κ ℤ := M * Q
  have hP : ∀ i s, P i s = M i (a s) := by
    intro i s; simp [P, Q, Matrix.mul_apply]
  let Γ : Matrix κ κ ℤ := Pᵀ * P
  have zModGt_8 : ∀ {X Y : Type} [Fintype Y] (A : Matrix X Y ℤ) (u : Y → ℤ),
      f ∘ (A *ᵥ u) = A.map f *ᵥ (f ∘ u) := fun A u => funext fun i => RingHom.map_mulVec f A u i
  have hColIdentity : ∀ u : κ → ℚ, P.map f *ᵥ u = ∑ s, u s • col (a s) := by
    intro u; ext i; simp [mulVec, dotProduct, Finset.sum_apply, hP, col, mul_comm]
  have hColIdentity_4 : M.map f *ᵥ v = ∑ j, v j • col j := by
    ext i; simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  obtain ⟨y, hy⟩ : ∃ y : κ → ℚ, P.map f *ᵥ y = f ∘ c := by
    have hmem : f ∘ c ∈ Submodule.span ℚ (Set.range (col ∘ a)) := by
      rw [hspanImpl, ← hvImpl, hColIdentity_4]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    exact ⟨y, by rw [hColIdentity]; exact hy⟩
  have hΓ : Γ.map f = (P.map f)ᵀ * P.map f := by simp [Γ, Matrix.map_mul, Matrix.transpose_map]
  have hMatrixIdentity_13 : (Γ.map f).det = f Γ.det := by rw [RingHom.map_det]; rfl
  have hdetImpl : Γ.det ≠ 0 := by
    intro h0
    have h0Impl : (Γ.map f).det = 0 := by rw [hMatrixIdentity_13, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0Impl
    have hAsIdealIff : P.map f *ᵥ u = 0 := by
      have h1 : (P.map f *ᵥ u) ⬝ᵥ (P.map f *ᵥ u) = 0 := by
        have h2 : u ⬝ᵥ (Γ.map f *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
        rwa [hΓ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h1
    rw [hColIdentity] at hAsIdealIff
    exact hu0 (funext (Fintype.linearIndependent_iff.1 hli u hAsIdealIff))
  let ws : κ → ℤ := Γ.adjugate *ᵥ (Pᵀ *ᵥ c)
  have hadj : Γ.adjugate.map f = (Γ.map f).adjugate := RingHom.map_adjugate f Γ
  have hDetIdentity_19 : f ∘ ws = f Γ.det • y := by
    rw [zModGt_8, zModGt_8, hadj, Matrix.transpose_map, ← hy, mulVec_mulVec y (P.map f)ᵀ, ← hΓ, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec, hMatrixIdentity_13]
  have hws : P *ᵥ ws = Γ.det • c := by
    have h1 : f ∘ (P *ᵥ ws) = f ∘ (Γ.det • c) := by
      rw [zModGt_8, hDetIdentity_19, mulVec_smul, hy]
      ext i; simp
    funext i
    exact Int.cast_injective (congrFun h1 i)
  set E : ℕ := r * B * B + 1 with hE
  have habs : ∀ {x : ℤ} {b : ℕ}, x.natAbs ≤ b → |x| ≤ (b : ℤ) := fun h => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have hnatImpl : ∀ {x : ℤ} {b : ℕ}, |x| ≤ (b : ℤ) → x.natAbs ≤ b := fun h => by
    rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  have hCoeffEqZeroOfTotalDegreeLt_3 : ∀ i s, |P i s| ≤ (B : ℤ) := fun i s => by rw [hP]; exact habs (hM _ _)
  have hCardEqBy_172 : (card R : ℤ) * ((B : ℤ) * B) ≤ E := by
    have : (card R : ℤ) ≤ r := by exact_mod_cast hr
    push_cast [hE]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) B) (Nat.cast_nonneg (α := ℤ) B)]
  have hCoeffEqZeroOfTotalDegreeLt : ∀ s t, |Γ s t| ≤ (E : ℤ) := fun s t => by
    change |(Pᵀ * P) s t| ≤ _
    rw [Matrix.mul_apply']
    exact (cardBound_285 _ _ (fun i => hCoeffEqZeroOfTotalDegreeLt_3 i s) (fun i => hCoeffEqZeroOfTotalDegreeLt_3 i t)).trans hCardEqBy_172
  have hCoeffEqZeroOfTotalDegreeLt_2 : ∀ s, |(Pᵀ *ᵥ c) s| ≤ (E : ℤ) := fun s =>
    (cardBound_285 (fun i => P i s) c (fun i => hCoeffEqZeroOfTotalDegreeLt_3 i s) (fun i => habs (hc i))).trans hCardEqBy_172
  have hE1 : (1 : ℤ) ≤ E := by rw [hE]; exact_mod_cast Nat.le_add_left 1 _
  have skelInProof_2 : ∀ X : Matrix κ κ ℤ, (∀ s t, |X s t| ≤ E) → |X.det| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro X hX
    refine (Matrix.det_le (abv := AbsoluteValue.abs) hX).trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hκ) (pow_le_pow_right₀ hE1 hκ) (by positivity)
      (by positivity)
  have hIntermediateFieldAdjoin : ∀ s t, |Γ.adjugate s t| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro s t
    rw [adjugate_apply]
    refine skelInProof_2 _ fun i j => ?_
    rcases eq_or_ne i t with rfl | hi
    · rw [updateRow_self]
      rcases eq_or_ne j s with rfl | hj
      · simpa using hE1
      · simp [hj]
    · rw [updateRow_ne hi]; exact hCoeffEqZeroOfTotalDegreeLt i j
  have hPowIdentity_763 : ∀ s, |ws s| ≤ ((n * (n ! * E ^ n * E) : ℕ) : ℤ) := fun s => by
    refine (cardBound_285 (fun t => Γ.adjugate s t) _ (hIntermediateFieldAdjoin s) hCoeffEqZeroOfTotalDegreeLt_2).trans ?_
    have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
    push_cast
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hwb : ∀ j, |(Q *ᵥ ws) j| ≤ ((n * (n * (n ! * E ^ n * E)) : ℕ) : ℤ) := fun j => by
    refine (cardBound_285 (fun s => Q j s) ws (X := 1) (fun s => ?_) hPowIdentity_763).trans ?_
    · simp only [Q, of_apply]; split_ifs <;> simp
    · have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
      push_cast
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  refine ⟨Γ.det.natAbs, Γ.det.sign • (Q *ᵥ ws), Int.natAbs_pos.2 hdetImpl, hnatImpl (skelInProof_2 Γ hCoeffEqZeroOfTotalDegreeLt), fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hdetImpl, one_mul]
    exact hnatImpl (hwb j)
  · rw [mulVec_smul, mulVec_mulVec, hws, smul_smul, Int.sign_mul_self_eq_natAbs]
end MatrixMvPolynomialCondition_2

theorem sumBound_224 {σ : Type} (d : σ →₀ ℕ) (i : σ) : d i ≤ d.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

section charFunDualInProof
variable {σ : Type} [Fintype σ]

open Classical in
def finsuppFiniteOfDegreeLe (σ : Type) [Fintype σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => k)).filter fun d => (d.sum fun _ e => e) ≤ k

theorem sumIff_6 {k : ℕ} {d : σ →₀ ℕ} : d ∈ finsuppFiniteOfDegreeLe σ k ↔ (d.sum fun _ e => e) ≤ k := by
  simp only [finsuppFiniteOfDegreeLe, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  rw [Finsupp.le_def]
  intro i
  simpa using (sumBound_224 d i).trans h

theorem cardBound_243 (k : ℕ) : (finsuppFiniteOfDegreeLe σ k).card ≤ (k + 1) ^ card σ := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finsupp.card_Iic]
  calc _ ≤ (k + 1) ^ (Finsupp.equivFunOnFinite.symm fun _ : σ => k).support.card :=
        Finset.prod_le_pow_card _ _ _ fun i _ => by simp
    _ ≤ (k + 1) ^ card σ := Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ _)

variable {R : Type} [CommRing R] {μ ι : Type}

def matrixInProof_168 (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    Matrix (μ × finsuppFiniteOfDegreeLe σ E) (ι × finsuppFiniteOfDegreeLe σ D) R :=
  Matrix.of fun p q => if (q.2 : σ →₀ ℕ) ≤ p.2 then (A p.1 q.1).coeff (p.2 - q.2) else 0

def polynomialMvPolynomial_22 (D : ℕ) (w : ι × finsuppFiniteOfDegreeLe σ D → R) : ι → MvPolynomial σ R :=
  fun i => ∑ d : finsuppFiniteOfDegreeLe σ D, monomial (d : σ →₀ ℕ) (w (i, d))

theorem coeffEqRange_3 (D : ℕ) (w : ι × finsuppFiniteOfDegreeLe σ D → R) (i : ι) (d : σ →₀ ℕ) :
    (polynomialMvPolynomial_22 D w i).coeff d = if h : d ∈ finsuppFiniteOfDegreeLe σ D then w (i, ⟨d, h⟩) else 0 := by
  classical
  simp only [polynomialMvPolynomial_22, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨d, h⟩]
    · simp
    · intro d' hd'
      have : (d' : σ →₀ ℕ) ≠ d := fun e => hd' (Subtype.ext e)
      simp [this]
  · refine Finset.sum_eq_zero fun d' _ => ?_
    have : (d' : σ →₀ ℕ) ≠ d := fun e => h (e ▸ d'.2)
    simp [this]

theorem totalDegreeLeD_7 (D : ℕ) (w : ι × finsuppFiniteOfDegreeLe σ D → R) (i : ι) :
    (polynomialMvPolynomial_22 D w i).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun d _ => (totalDegree_monomial_le _ _).trans (sumIff_6.1 d.2)

theorem coeffEqY (D : ℕ) (x : ι → MvPolynomial σ R) (hx : ∀ i, (x i).totalDegree ≤ D) :
    polynomialMvPolynomial_22 D (fun q => (x q.1).coeff q.2) = x := by
  funext i
  ext d
  rw [coeffEqRange_3]
  split_ifs with h
  · rfl
  · refine (coeff_eq_zero_of_totalDegree_lt ((hx i).trans_lt ?_)).symm
    rw [sumIff_6, not_le] at h
    exact h

theorem coeffEqMatrix_2 [Fintype ι] (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) (w : ι × finsuppFiniteOfDegreeLe σ D → R)
    (m : μ) (e : finsuppFiniteOfDegreeLe σ E) : ((A *ᵥ polynomialMvPolynomial_22 D w) m).coeff e = (matrixInProof_168 A D E *ᵥ w) (m, e) := by
  simp [mulVec, dotProduct, polynomialMvPolynomial_22, Finset.mul_sum, coeff_mul_monomial', matrixInProof_168,
    Fintype.sum_prod_type]

theorem matrixIdentity_1229 {S : Type} [CommRing S] (f : R →+* S) (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    matrixInProof_168 (A.map (map f)) D E = (matrixInProof_168 A D E).map f := by
  ext p q
  simp only [matrixInProof_168, of_apply, map_apply, coeff_map]
  split_ifs <;> simp

end charFunDualInProof

theorem coeffLeSupport {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded g p) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ 2 ^ g := by
  classical
  by_cases ha : a ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
  · simp [notMem_support_iff.1 ha]

theorem addLeFactorial {G G' : ℕ → ℕ} (hL : Lift G G') {g β D P Q E : ℕ} (hβ : β ≤ G g) (hD : D = g + β)
    (hP : P = (D + g + 1) ^ g) (hQ : Q = g * P) (hE : E = Q * 2 ^ g * 2 ^ g + 1) :
    D ≤ G' g ∧ Q ! * E ^ Q ≤ G' g ∧ P * (Q * (Q * (Q ! * E ^ Q * E))) ≤ G' g := by
  subst hD hP hQ hE
  have h := hL.1
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : β ≤ G^[1] g := by simpa using hβ
  have hD2Impl : g + β ≤ G^[2] g := h.add_memInProof (h.up h0 (by norm_num)) h1
  have honeImpl : 1 ≤ G^[2] g := le_trans (by norm_num) (h.powBoundInProof_7 g)
  have hCastSuccIdentity : g + β + g ≤ G^[3] g := h.add_memInProof hD2Impl (h.up h0 (by norm_num))
  have hPowEqAddMem_11 : g + β + g + 1 ≤ G^[4] g := h.add_memInProof hCastSuccIdentity (h.up honeImpl (by norm_num))
  have ncardInProof_6 : (g + β + g + 1) ^ g ≤ G^[5] g := h.derivIdealSheafIterate_pow_le hPowEqAddMem_11 (h.up h0 (by norm_num))
  have hLogEqBy_43 : g * (g + β + g + 1) ^ g ≤ G^[6] g := h.mulLeMax (h.up h0 (by norm_num)) ncardInProof_6
  have hB : 2 ^ g ≤ G^[1] g := h.powLeExp h0
  have h7 := h.mulLeMax hLogEqBy_43 (h.up hB (by norm_num))
  have h8Impl := h.mulLeMax h7 (h.up hB (by norm_num))
  have hPowEqPowLePowRightOfLeOne := h.add_memInProof h8Impl (h.up honeImpl (by norm_num))
  have hF := h.factorialLeExp hLogEqBy_43
  have hGt_9 := h.derivIdealSheafIterate_pow_le hPowEqPowLePowRightOfLeOne (h.up hLogEqBy_43 (by norm_num))
  have hN := h.mulLeMax (h.up hF (by norm_num)) hGt_9
  have h12 := h.mulLeMax hN (h.up hPowEqPowLePowRightOfLeOne (by norm_num))
  have h13 := h.mulLeMax (h.up hLogEqBy_43 (by norm_num)) h12
  have depCondition_6 := h.mulLeMax (h.up hLogEqBy_43 (by norm_num)) h13
  have depInProof_131 := h.mulLeMax (h.up ncardInProof_6 (by norm_num)) depCondition_6
  exact ⟨hL.le hD2Impl (by norm_num), hL.le hN (by norm_num), hL.le depInProof_131 (by norm_num)⟩

theorem hcardMvPolynomial : LiftCondition_51 := by
  intro hH G G' hL lKCondition g σ μ ι _ _ _ A b hA hb aevalElim_16
  classical
  obtain ⟨hcard, hAb⟩ := hA
  have hmapImpl : ∀ p : MvPolynomial σ ℤ, (mvPolynomialInProof_39 ℚ p).totalDegree ≤ p.totalDegree := fun p =>
    Finset.sup_mono (support_map_subset (Int.castRingHom ℚ) p)
  have hβ : degreeBoundImpl (card σ) g ≤ G g := lKCondition _ _ (by omega)
  obtain ⟨x, hx⟩ := aevalElim_16
  obtain ⟨x', hWittVectorIdentity_4, hMvPolynomial_56⟩ := (hH g ℚ σ μ ι (A.map (mvPolynomialInProof_39 ℚ)) (by omega)
    (fun m i => (hmapImpl _).trans (hAb m i).1)).2 x g fun m => by
      rw [hx]; exact (hmapImpl _).trans (hb m).1
  obtain ⟨D, hD⟩ : ∃ D, D = g + degreeBoundImpl (card σ) g := ⟨_, rfl⟩
  rw [← hD] at hMvPolynomial_56
  obtain ⟨P, hP⟩ : ∃ P, P = (D + g + 1) ^ g := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g * P := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Q * 2 ^ g * 2 ^ g + 1 := ⟨_, rfl⟩
  obtain ⟨hDle, hNle, hSLeMul⟩ := addLeFactorial hL hβ hD hP hQ hE
  have hCardIdentity_6 : ∀ k ≤ D + g, card (finsuppFiniteOfDegreeLe σ k) ≤ P := fun k hk => by
    rw [Fintype.card_coe, hP]
    exact (cardBound_243 k).trans ((Nat.pow_le_pow_left (show k + 1 ≤ D + g + 1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let c : μ × finsuppFiniteOfDegreeLe σ (D + g) → ℤ := fun p => (b p.1).coeff p.2
  obtain ⟨N, w, inlInr, hN, hw, hInlIdentity_3⟩ := natAbsDistinct (matrixInProof_168 A D (D + g)) c (r := Q) (n := Q)
    (B := 2 ^ g) (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (hCardIdentity_6 _ le_rfl))
    (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (hCardIdentity_6 _ (by omega)))
    (fun p q => by
      simp only [matrixInProof_168, of_apply]
      split_ifs
      · exact coeffLeSupport (hAb _ _) _
      · simp)
    (fun p => coeffLeSupport (hb _) _)
    ⟨fun q => (x' q.1).coeff q.2, by
      ext ⟨m, e⟩
      rw [← matrixIdentity_1229, ← coeffEqMatrix_2, coeffEqY D x' hMvPolynomial_56, hWittVectorIdentity_4, hx]
      simp [c, coeff_map]⟩
  simp only [← hE] at hN hw
  refine ⟨N, polynomialMvPolynomial_22 D w, inlInr, hNle.trans' hN, fun i => ⟨(totalDegreeLeD_7 D w i).trans hDle, ?_⟩, ?_⟩
  · have hsub : (polynomialMvPolynomial_22 D w i).support ⊆ finsuppFiniteOfDegreeLe σ D := fun d hd => by
      rw [mem_support_iff, coeffEqRange_3] at hd
      by_contra h
      exact hd (by simp [h])
    calc ∑ a ∈ (polynomialMvPolynomial_22 D w i).support, ((polynomialMvPolynomial_22 D w i).coeff a).natAbs
        ≤ ∑ a ∈ finsuppFiniteOfDegreeLe σ D, ((polynomialMvPolynomial_22 D w i).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ ≤ ∑ _a ∈ finsuppFiniteOfDegreeLe σ D, Q * (Q * (Q ! * E ^ Q * E)) :=
          Finset.sum_le_sum fun a ha => by simp only [coeffEqRange_3, ha, ↓reduceDIte]; exact hw _
      _ ≤ P * (Q * (Q * (Q ! * E ^ Q * E))) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by simpa using hCardIdentity_6 D (by omega))
      _ ≤ G' g := hSLeMul
      _ ≤ 2 ^ G' g := (G' g).lt_two_pow_self.le
  · funext m
    ext e
    by_cases he : e ∈ finsuppFiniteOfDegreeLe σ (D + g)
    · rw [coeffEqMatrix_2 A D (D + g) w m ⟨e, he⟩, hInlIdentity_3]
      rw [Pi.smul_apply, Pi.smul_apply, coeff_smul]
      simp [c]
    · have hlt : D + g < ∑ i ∈ e.support, e i := by
        rw [sumIff_6, not_le] at he
        exact he
      have hAx : ((A *ᵥ polynomialMvPolynomial_22 D w) m).totalDegree ≤ D + g :=
        totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by
          have := (hAb m i).1
          have := totalDegreeLeD_7 D w i
          beta_reduce
          omega)
      rw [coeff_eq_zero_of_totalDegree_lt (hAx.trans_lt hlt), Pi.smul_apply, coeff_smul,
        coeff_eq_zero_of_totalDegree_lt (((hb m).1.trans (by omega)).trans_lt hlt), smul_zero]

end Arithmetic.EffectiveAlgebra
