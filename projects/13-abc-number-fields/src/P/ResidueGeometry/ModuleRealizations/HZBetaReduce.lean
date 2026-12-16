import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace ArithmeticAllDegreesFormCondition_55

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeffIdentity_199 {x y : WittVectorSubfieldCarrier p} {n : ℕ} (hn : 0 < n) (h : (p : WittVectorSubfieldCarrier p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem coeffCoeffIdentity_2 {A σ : Type} {w w' : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : WittVectorSubfieldCarrier p) ^ n ∣ w α l - w' α l) : OrthonormalCondition w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeffIdentity_199 hn (h α l)
  unfold OrthonormalCondition
  rw [← e]
  exact hw

theorem matrixInProof_641 {A : Type} {r : A → WittVectorSubfieldCarrier p} (a : A) (ha : r a = 1) :
    OrthonormalCondition (matrixInProof_289 r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [matrixInProof_289, ha] at this

theorem sumIdentity_433 (hcongInProof_3 : PrimeSubfieldCondition_4) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → WittVectorSubfieldCarrier p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PrimeFieldClosure p),
      (∀ a, (p : WittVectorSubfieldCarrier p) ^ n ∣ r a - singleWittVector k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => hcongInProof_3 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : singleWittVector (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [singleWittVector, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : WittVectorSubfieldCarrier p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            WittVectorSubfieldCarrier p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distBound_28 {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (ResidueGeometry.boxSum s u) (ResidueGeometry.boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold ResidueGeometry.boxSum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem distLeD {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (ResidueGeometry.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (ResidueGeometry.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (distBound_28 _ _ _).trans ?_
  simp only [RadialMetricAction.distIdentity]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem dBound_8 {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
  {ξ : SubmoduleZModCarrier W n}

theorem elimEqMatrix_4 (hT : BaseSubmoduleZModRuleData ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (V : B → MixedSampleSpace → ZMod (p ^ n)) (hZV : IsUniformLocal fun ω α => Sum.elim Z V α ω)
    (g : B → WittVectorSubfieldCarrier p) (hg : OrthonormalCondition (matrixInProof_289 g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (matrixInProof_289 (Sum.elim 0 g)) a = ξ V (matrixInProof_289 g) a := by
  have hV : IsUniformLocal fun ω b => V b ω := hZV.reindexImpl (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have eVImpl : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have vAddRingChar : matrixInProof_289 g * M.map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_289 (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, matrixInProof_289, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (matrixInProof_289 g) a hZV (by simp only [eVImpl]; exact hV) hg
  simp only [eVImpl, vAddRingChar] at h
  exact h.symm

omit [NeZero p] in
theorem matrixIdentity_599 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : PrimeFieldClosure p) :
    matrixInProof_289 (Sum.elim (Pi.single k ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      matrixInProof_184 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [matrixInProof_289, matrixInProof_184, Pi.single_apply]

theorem distLeSum_12 (hT : BaseSubmoduleZModRuleData ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → MixedSampleSpace → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → MixedSampleSpace → ZMod (p ^ n)) (hZV : IsUniformLocal fun ω α => Sum.elim Z V α ω)
    (hElimGt_2 : IsUniformLocal fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → PrimeFieldClosure p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (matrixInProof_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (matrixInProof_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (elimMatrix_3 ξ Z V k c t j i) (elimMatrix_3 ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := matrixInProof_641
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : WittVectorSubfieldCarrier p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold elimMatrix_3
  beta_reduce
  rw [elimEqMatrix_4 hT Z V hZV _ hg, elimEqMatrix_4 hT Z' V hElimGt_2 _ hg]
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (distBound_28 _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [matrixIdentity_599]
  exact hD q

end Rule

end ArithmeticAllDegreesFormCondition_55

theorem hZBetaReduce : ArithmeticAllDegreesFormCondition_55 := by
  intro hlim hcongInProof_3 spanUniv_33 coreInProof_95 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j hZImpl hZ' hvImpl
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, zeroLeCardDistinct, hsum⟩ := ArithmeticAllDegreesFormCondition_55.sumIdentity_433 hcongInProof_3 n (v ())
  have hcong : ∀ α q, (p : WittVectorSubfieldCarrier p) ^ n ∣ v α q - matrixInProof_289 (singleWittVector k c t) α q := fun _ q => zeroLeCardDistinct q
  have hv' : OrthonormalCondition (matrixInProof_289 (singleWittVector k c t)) := ArithmeticAllDegreesFormCondition_55.coeffCoeffIdentity_2 hvImpl hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [matrixInProof_289, singleWittVector]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ hZImpl hvImpl hcong, hT.congr Z' v _ _ hZ' hvImpl hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(ResidueGeometry.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(ResidueGeometry.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine ArithmeticAllDegreesFormCondition_55.dBound_8 (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, hZV, hElimGt_2, hdescInProof⟩ := hT.indepFunGt (B := Fin (N + 1) × Fin L) Z Z' hZImpl hZ'
  have h1 := spanUniv_33 p W n ζ ξ κ hfr Z N L V k c t j hZV hv'
  have h2 := spanUniv_33 p W n ζ ξ κ hfr Z' N L V k c t j hElimGt_2 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := ArithmeticAllDegreesFormCondition_55.distLeD (elimMatrix_3 ξ Z V k c t j)
      (elimMatrix_3 ξ Z' V k c t j) fun i =>
    ArithmeticAllDegreesFormCondition_55.distLeSum_12 hT Z Z' V hZV hElimGt_2 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(ResidueGeometry.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        coreInProof_95 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V hZV hElimGt_2 hdescInProof (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
