module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

variable {g M : ℕ}

def matrixInProof_689 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def arithmeticAbelianHeights_149 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def elimInProof_108 (c : CharZeroDerivationRankGermData g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def toNatEmodNonneg (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def inlInr_112 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : CharZeroDerivationRankGermData g M :=
  (fun j => toNatEmodNonneg hM (v (Sum.inl j)), fun j => toNatEmodNonneg hM (v (Sum.inr j)))

def inlInrMatrix (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : CharZeroDerivationRankGermData g M) : CharZeroDerivationRankGermData g M :=
  inlInr_112 hM
    (matrixInProof_689 γ *ᵥ elimInProof_108 c + ((M / 2 : ℕ) : ℤ) • arithmeticAbelianHeights_149 γ)

theorem toNatOfNonnegEmodNonnegEq_2 (hM : 0 < M) (x : ℤ) : (((toNatEmodNonneg hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [toNatEmodNonneg]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem elimIdentity_50 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    elimInProof_108 (inlInr_112 hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [elimInProof_108, inlInr_112, Sum.elim_inl, Sum.elim_inr,
      toNatOfNonnegEmodNonnegEq_2]

theorem elimNonneg_2 (c : CharZeroDerivationRankGermData g M) (i : Fin g ⊕ Fin g) :
    0 ≤ elimInProof_108 c i ∧ elimInProof_108 c i < M := by
  rcases i with j | j <;> simp only [elimInProof_108, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem injectiveElim_6 :
    Function.Injective (elimInProof_108 : CharZeroDerivationRankGermData g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [elimInProof_108, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [elimInProof_108, Sum.elim_inr] at this
    exact_mod_cast this

theorem matrixEqMul_75 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    matrixInProof_689 γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [matrixInProof_689, J, fromBlocks_multiply, fromBlocks_neg]

theorem matrixEqOne_143 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : matrixInProof_689 γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc matrixInProof_689 γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [matrixEqMul_75, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem matrixEqOne_85 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * matrixInProof_689 γ = 1 :=
  mul_eq_one_comm.mp (matrixEqOne_143 hγ)

private theorem zMOD_8 {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem zMOD_11 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (matrixInProof_689 γ *ᵥ v) i ≡ (matrixInProof_689 γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := zMOD_8 γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, matrixEqOne_85 hγ, one_mulVec,
    one_mulVec] at this

theorem injectiveInProof_180 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (inlInrMatrix γ hM) := by
  intro c₁ c₂ h
  apply injectiveElim_6
  have h' := congrArg elimInProof_108 h
  simp only [inlInrMatrix, elimIdentity_50] at h'
  funext i
  have hmodImpl : elimInProof_108 c₁ i ≡ elimInProof_108 c₂ i [ZMOD M] :=
    zMOD_11 hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := elimNonneg_2 c₁ i
  have h₂ := elimNonneg_2 c₂ i
  unfold Int.ModEq at hmodImpl
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at hmodImpl

def equivOfBijective_7 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M :=
  Equiv.ofBijective _ (injectiveInProof_180 hγ hM).bijective_of_finite

theorem arithmeticAbelianHeightsEq_5 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) :
    equivOfBijective_7 hγ hM c = inlInrMatrix γ hM c := rfl


def inlToNat (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def elimInProof_90 (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def matrixElim_14 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  inlToNat fun i => (matrixInProof_689 γ *ᵥ elimInProof_90 e) i % 2

private theorem elimEqW {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    elimInProof_90 (inlToNat w) = w := by
  funext i
  rcases i with j | j <;> simp only [elimInProof_90, inlToNat, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem elimEqE (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    inlToNat (elimInProof_90 e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [inlToNat, elimInProof_90]

private theorem elimNonneg_3 {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ elimInProof_90 e i ∧ elimInProof_90 e i < 2 := by
  rcases i with j | j
  · simp only [elimInProof_90, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [elimInProof_90, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem eIdentity_24 {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (heImpl : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, elimInProof_90 e i ≡ elimInProof_90 e' i [ZMOD 2]) : e = e' := by
  rw [← elimEqE e, ← elimEqE e']
  congr 1
  funext i
  have h₁ := elimNonneg_3 he i
  have h₂ := elimNonneg_3 heImpl i
  have := h i
  unfold Int.ModEq at this
  omega

theorem bijOnStrictBound {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (matrixElim_14 γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      inlToNat (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [inlToNat]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' heImpl h => ?_, fun e he => ?_⟩
  · apply eIdentity_24 he heImpl
    refine zMOD_11 hγ fun i => ?_
    have := congrArg elimInProof_90 h
    simp only [matrixElim_14, elimEqW (hnn _)] at this
    exact congrFun this i
  · refine ⟨inlToNat fun i => (γᵀ *ᵥ elimInProof_90 e) i % 2, hmaps _, ?_⟩
    apply eIdentity_24 (hmaps _) he
    intro i
    simp only [elimEqW (hnn _)]
    have h₁ : (matrixInProof_689 γ *ᵥ fun i => (γᵀ *ᵥ elimInProof_90 e) i % 2) i ≡
        (matrixInProof_689 γ *ᵥ (γᵀ *ᵥ elimInProof_90 e)) i [ZMOD 2] :=
      zMOD_8 _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, matrixEqOne_143 hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def arithmeticAbelianHeights_297 (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem elimIdentity_108 (c : CharZeroDerivationRankGermData g M) :
    eqnInProof_2 M c = inlToNat (arithmeticAbelianHeights_297 M (elimInProof_108 c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [eqnInProof_2, inlToNat, arithmeticAbelianHeights_297, elimInProof_108, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem elimIff_12 (c : CharZeroDerivationRankGermData g M) :
    EqnCondition_4 M c ↔ ∀ i, (M : ℤ) ∣ 4 * elimInProof_108 c i := by
  simp only [EqnCondition_4, Sum.forall, elimInProof_108, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem matrixElimIdentity_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : CharZeroDerivationRankGermData g M} (hc : EqnCondition_4 M c) :
    EqnCondition_4 M (inlInrMatrix γ hM c) ∧
      eqnInProof_2 M (inlInrMatrix γ hM c) = matrixElim_14 γ (eqnInProof_2 M c) := by
  rw [elimIff_12] at hc ⊢
  set v := elimInProof_108 c
  set L := matrixInProof_689 γ
  set s := arithmeticAbelianHeights_149 γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hValuePos_36 : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have hLamIdentity_4 : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, elimInProof_108 (inlInrMatrix γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [inlInrMatrix, elimIdentity_50, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have hkeyImpl : ∀ i, 4 * elimInProof_108 (inlInrMatrix γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination hLamIdentity_4 i - 2 * s i * hValuePos_36
  refine ⟨fun i => ⟨_, hkeyImpl i⟩, ?_⟩
  rw [elimIdentity_108, elimIdentity_108, matrixElim_14,
    elimEqW (fun i => by simp only [arithmeticAbelianHeights_297]; omega)]
  congr 1
  funext i
  simp only [arithmeticAbelianHeights_297]
  rw [hkeyImpl i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    zMOD_8 _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem toEmbeddingInProof_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (CharZeroDerivationRankGermData g M)) (hT : BijOnCondition M T) :
    BijOnCondition M (T.map (equivOfBijective_7 hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := bijOnStrictBound hγ
  have hact := fun c (hc : c ∈ T) => matrixElimIdentity_2 (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, arithmeticAbelianHeightsEq_5, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, arithmeticAbelianHeightsEq_5, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', heImpl, rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn heImpl
    refine ⟨equivOfBijective_7 hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [arithmeticAbelianHeightsEq_5, (hact c hc).2]

end Arithmetic.AbelianHeights
