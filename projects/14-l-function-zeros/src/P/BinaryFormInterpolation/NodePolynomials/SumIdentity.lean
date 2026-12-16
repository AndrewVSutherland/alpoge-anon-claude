module

public import P.BinaryFormInterpolation.NodePolynomials.Delta

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

namespace SumIccSuccTopInfSupAssocOfLeTheory

section htsInProof_4

variable {A : Type} [CommRing A]

theorem matrixIdentity_999 (a c i j e : ℕ) (h : c + j ≤ i) :
    polyMulMatrix (Polynomial.X ^ a : A[X]) i e * polyMulMatrix (Polynomial.X ^ c) j i = polyMulMatrix (Polynomial.X ^ (a + c)) j e := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨c + n, by have := n.isLt; omega⟩]
  · simp [add_assoc]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ c + n := fun h' => hm (Fin.ext h')
    simp [hm']
  · simp

theorem truncEqZero_3 (b c i j : ℕ) (h : b ≤ c) :
    trunc A b i * polyMulMatrix (Polynomial.X ^ c : A[X]) j i = 0 := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [trunc, polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hr := r.isLt
  by_cases h1 : (r : ℕ) = m
  · have h2 : ¬ ((m : ℕ) = c + n) := by omega
    simp [h2]
  · simp [h1]

theorem selGtAdd (a i e : ℕ) (h : a + i ≤ e) :
    selImpl A (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)) * polyMulMatrix (Polynomial.X ^ a : A[X]) i e = 1 := by
  ext m n
  erw [Matrix.mul_apply]
  simp only [selImpl, polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a + m, by have := m.isLt; omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro r _ hr
    simp [hr]
  · simp

theorem matrixEqOne_109 (e : ℕ) : polyMulMatrix (Polynomial.X ^ 0 : A[X]) e e = 1 := by
  ext r n
  simp [polyMulMatrix, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

end htsInProof_4

section NumberFieldHeightOneSpectrum_3

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem subEqBot_22 (a i e : ℕ) (h : a + i ≤ e) :
    ((⊥ : M.Sub (Fin e)).comap (polyMulMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ((⊥ : M.Sub (Fin e)).comap (polyMulMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i))
      ≤ (((⊥ : M.Sub (Fin i)).comap
          (selImpl K (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)))).comap
          (polyMulMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) := SubmoduleSystem.Sub.monotoneSetoid _ bot_le
    _ = ⊥ := by rw [SubmoduleSystem.Sub.comapEqV, selGtAdd a i e h, SubmoduleSystem.Sub.comapIffValuation_4]

theorem matrixIdentity_1094 (a i e : ℕ) (h : a + i ≤ e) (S : M.Sub (Fin i)) :
    FiniteMassSubmoduleSystem.rank (S.map (polyMulMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin e)) = FiniteMassSubmoduleSystem.rank S := by
  have hl := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (polyMulMatrix (Polynomial.X ^ a : K[X]) i e) S
  rw [subEqBot_22 a i e h, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero] at hl
  exact hl.symm

theorem comapSubmoduleIdentity_102 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι K}
    (ht : ((⊥ : M.Sub κ).comap t : M.Sub ι) = ⊥) (T : M.Sub κ) (K₀ : M.Sub ι) :
    ((T ⊔ K₀.map t).comap t : M.Sub ι) = T.comap t ⊔ K₀ := by
  have hinj : ∀ S : M.Sub ι, ((S.map t).comap t : M.Sub ι) = S := fun S => by
    rw [SubmoduleSystem.Sub.algebraMapEqI, ht, sup_bot_eq]
  calc ((T ⊔ K₀.map t).comap t : M.Sub ι)
      = ((((T ⊔ K₀.map t).comap t : M.Sub ι).map t).comap t : M.Sub ι) := (hinj _).symm
    _ = (((T.comap t ⊔ K₀ : M.Sub ι)).map t).comap t := by
        rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, SubmoduleSystem.Sub.subDirectSumSubmodules, SubmoduleSystem.Sub.comapSubmoduleEqSub,
          (inf_sup_assoc_of_le T (SubmoduleSystem.Sub.monoIdentity t (le_top : K₀ ≤ ⊤)))]
    _ = T.comap t ⊔ K₀ := hinj _

theorem subIdentity_286 (b i : ℕ) (hb : b ≤ i) :
    ((⊥ : M.Sub (Fin b)).comap (trunc K b i) : M.Sub (Fin i)) =
      (⊤ : M.Sub (Fin (i - b))).map (polyMulMatrix (Polynomial.X ^ b : K[X]) (i - b) i) := by
  refine le_antisymm ?_ ?_
  · rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at hx
    rw [SubmoduleSystem.Sub.specIffTop]
    refine ⟨fun m => x ⟨m + b, by have := m.isLt; omega⟩, by simp, ?_⟩
    funext r
    rw [arithmeticActionEqSum]
    simp only [polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
    by_cases hr : b ≤ (r : ℕ)
    · rw [Finset.sum_eq_single ⟨r - b, by have := r.isLt; omega⟩]
      · rw [ite_eq_left (by dsimp only; omega), one_smul]
        congr 1
        ext
        dsimp only
        omega
      · intro m _ hm
        rw [ite_eq_right, zero_smul]
        intro h'
        apply hm
        ext
        dsimp only
        omega
      · simp
    · rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), zero_smul]]
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [arithmeticActionEqSum, Finset.sum_eq_single r] at h0
      · simpa [trunc] using h0.symm
      · intro m _ hm
        rw [trunc, ite_eq_right, zero_smul]
        intro h'
        exact hm (Fin.ext h'.symm)
      · simp
  · rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.comapEqV, truncEqZero_3 b b i (i - b) le_rfl,
      SubmoduleSystem.Sub.comapSubmoduleEqTop]

theorem comapSubmoduleIdentity_104 (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {q e : ℕ}
    (h : q ≤ e) : (𝔟.supportMemIdeal g e).comap (polyMulMatrix (Polynomial.X ^ (e - q) : K[X]) q e) = 𝔟.supportMemIdeal g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact 𝔟.comapSubmoduleIdentity_12 hg q n

end NumberFieldHeightOneSpectrum_3

theorem bLeMul {intermediateFieldFrame b i : ℕ} (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) (hi : i ∈ iccImage intermediateFieldFrame b) :
    b ≤ i ∧ i ≤ 2 * intermediateFieldFrame := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_Icc] at ht
  refine ⟨Nat.le_mul_of_pos_left b (by omega), ?_⟩
  calc t * b ≤ 2 * intermediateFieldFrame / b * b := Nat.mul_le_mul_right b ht.2
    _ = 2 * intermediateFieldFrame := Nat.div_mul_cancel finiteIndexInProof_16

theorem addLeI {intermediateFieldFrame b i j : ℕ} (hj : j ∈ iccImage intermediateFieldFrame b) (hi : i ∈ iccImage intermediateFieldFrame b) (h : j < i) :
    j + b ≤ i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  have hst : s < t := Nat.lt_of_mul_lt_mul_right h
  calc s * b + b = (s + 1) * b := by ring
    _ ≤ t * b := Nat.mul_le_mul_right b hst

end SumIccSuccTopInfSupAssocOfLeTheory

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

open SumIccSuccTopInfSupAssocOfLeTheory in
theorem comapSubmoduleIdentity_50 {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame) {B : ℕ → SaturatedFamily A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).HasFiniteDegree) (v : Fin k) {i : ℕ} (hi : i ∈ iccImage F.intermediateFieldFrame b) :
    (((F.subInProof_46 b B v).comap (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame))).map
        (trunc ℚ b i) : A.M.Sub (Fin b)) = (B i).supportMemIdeal (F.E.g v) b := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  obtain ⟨hbiImpl, hSMembership_4⟩ := bLeMul finiteIndexInProof_16 hi
  apply le_antisymm
  · have key : F.subInProof_46 b B v ≤ (B i).supportMemIdeal (F.E.g v) (2 * F.intermediateFieldFrame) ⊔
        (((⊥ : A.M.Sub (Fin b)).comap (trunc ℚ b i) : A.M.Sub (Fin i)).map
          (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame)) : A.M.Sub (Fin (2 * F.intermediateFieldFrame))) := by
      unfold NodeInjInjectiveNodeData.subInProof_46 subInProof_93
      refine iSup₂_le fun j hj => ?_
      obtain ⟨hbj, hjR⟩ := bLeMul finiteIndexInProof_16 hj
      rcases le_or_gt i j with hij | hji
      · refine le_sup_of_le_left ?_
        rw [SubmoduleSystem.Sub.comapSubmoduleIff, comapSubmoduleIdentity_104 (B i) hg hjR]
        exact SaturatedFamily.iSupMonoSubmoduleSystemLe_2 (hB hij) _ _
      · refine le_sup_of_le_right ?_
        have hMatrixBound := addLeI hj hi hji
        calc _ ≤ ((⊤ : A.M.Sub (Fin j)).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - j)) j (2 * F.intermediateFieldFrame)) :
                A.M.Sub (Fin (2 * F.intermediateFieldFrame))) := SubmoduleSystem.Sub.monoIdentity _ le_top
          _ = (((⊤ : A.M.Sub (Fin j)).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (i - j)) j i) : A.M.Sub (Fin i)).map
                (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame)) : A.M.Sub (Fin (2 * F.intermediateFieldFrame))) := by
              rw [SubmoduleSystem.Sub.hIdentity]
              erw [matrixIdentity_999 (2 * F.intermediateFieldFrame - i) (i - j) i j (2 * F.intermediateFieldFrame) (by omega)]
              rw [show 2 * F.intermediateFieldFrame - i + (i - j) = 2 * F.intermediateFieldFrame - j by omega]
          _ ≤ _ := by
              refine SubmoduleSystem.Sub.monoIdentity _ ?_
              rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.comapEqV]
              erw [truncEqZero_3 b (i - j) i j (by omega)]
              rw [SubmoduleSystem.Sub.comapSubmoduleEqTop]
    have hK := comapSubmoduleIdentity_102 (M := A.M)
      (subEqBot_22 (2 * F.intermediateFieldFrame - i) i (2 * F.intermediateFieldFrame) (by omega))
      ((B i).supportMemIdeal (F.E.g v) (2 * F.intermediateFieldFrame)) ((⊥ : A.M.Sub (Fin b)).comap (trunc ℚ b i))
    rw [comapSubmoduleIdentity_104 (B i) hg hSMembership_4] at hK
    calc _ ≤ ((((B i).supportMemIdeal (F.E.g v) i ⊔ (⊥ : A.M.Sub (Fin b)).comap (trunc ℚ b i))).map
            (trunc ℚ b i) : A.M.Sub (Fin b)) :=
          SubmoduleSystem.Sub.monoIdentity _ ((SubmoduleSystem.Sub.monotoneSetoid _ key).trans hK.le)
      _ ≤ _ := by
          rw [SubmoduleSystem.Sub.subDirectSumSubmodules, (B i).truncIdentity hg hbiImpl]
          exact sup_le le_rfl (((SubmoduleSystem.Sub.comapSubmoduleIff (B := ⊥)).2 le_rfl).trans bot_le)
  · rw [← (B i).truncIdentity hg hbiImpl]
    refine SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_)
    unfold NodeInjInjectiveNodeData.subInProof_46 subInProof_93
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ iccImage F.intermediateFieldFrame b) =>
      (((B j).supportMemIdeal (F.E.g v) j).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - j)) j (2 * F.intermediateFieldFrame)) :
        A.M.Sub (Fin (2 * F.intermediateFieldFrame)))) i hi le_rfl

open SumIccSuccTopInfSupAssocOfLeTheory in
theorem sumIdentity_623 {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame) {B : ℕ → SaturatedFamily A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).HasFiniteDegree) (v : Fin k) :
    FiniteMassSubmoduleSystem.rank (F.subInProof_46 b B v) = b * ∑ i ∈ iccImage F.intermediateFieldFrame b, (B i).rank := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  have hm : 2 * F.intermediateFieldFrame / b * b = 2 * F.intermediateFieldFrame := Nat.div_mul_cancel finiteIndexInProof_16
  have step : ∀ s, s ≤ 2 * F.intermediateFieldFrame / b →
      FiniteMassSubmoduleSystem.rank (F.subInProof_46 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
        (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - s * b)) (s * b) (2 * F.intermediateFieldFrame)) : A.M.Sub (Fin (2 * F.intermediateFieldFrame))))
        = b * ∑ t ∈ Finset.Icc 1 s, (B (t * b)).rank := by
    intro s
    induction s with
    | zero =>
      intro _
      have htbImpl : ∀ j, j = 0 →
          ((⊤ : A.M.Sub (Fin j)).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - j)) j (2 * F.intermediateFieldFrame)) :
            A.M.Sub (Fin (2 * F.intermediateFieldFrame))) = ⊥ := by
        rintro j rfl
        have h0 : (⊤ : A.M.Sub (Fin 0)) = ⊥ := by
          ext x
          simp only [SubmoduleSystem.Sub.subEqTop_6, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_top, Submodule.mem_bot, true_iff]
          exact Subsingleton.elim _ _
        rw [h0, SubmoduleSystem.Sub.subEqBot_2]
      rw [htbImpl _ (Nat.zero_mul b), inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot]
      simp
    | succ s ih =>
      intro hs
      have e1 : (s + 1) * b = s * b + b := by ring
      have hi : (s + 1) * b ∈ iccImage F.intermediateFieldFrame b :=
        Finset.mem_image.2 ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, hs⟩, rfl⟩
      obtain ⟨hbiImpl, hSMembership_4⟩ := bLeMul finiteIndexInProof_16 hi
      have hSubsetAdjoinIdentity : ∀ j, j = s * b →
          F.subInProof_46 b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - j)) j (2 * F.intermediateFieldFrame)) :
            A.M.Sub (Fin (2 * F.intermediateFieldFrame))) =
          F.subInProof_46 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - s * b)) (s * b) (2 * F.intermediateFieldFrame)) : A.M.Sub (Fin (2 * F.intermediateFieldFrame))) := by
        rintro j rfl
        rfl
      have hC : F.subInProof_46 b B v ⊓ ((⊤ : A.M.Sub (Fin ((s + 1) * b))).map
            (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - (s + 1) * b)) ((s + 1) * b) (2 * F.intermediateFieldFrame)) :
              A.M.Sub (Fin (2 * F.intermediateFieldFrame))) =
          (((F.subInProof_46 b B v).comap (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - (s + 1) * b)) ((s + 1) * b) (2 * F.intermediateFieldFrame)) :
            A.M.Sub (Fin ((s + 1) * b))).map
            (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - (s + 1) * b)) ((s + 1) * b) (2 * F.intermediateFieldFrame))) := by
        rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_comm]
      have e2 : ((((F.subInProof_46 b B v).comap
            (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - (s + 1) * b)) ((s + 1) * b) (2 * F.intermediateFieldFrame)) :
              A.M.Sub (Fin ((s + 1) * b))) ⊓ (⊥ : A.M.Sub (Fin b)).comap (trunc ℚ b ((s + 1) * b))).map
            (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - (s + 1) * b)) ((s + 1) * b) (2 * F.intermediateFieldFrame)) :
              A.M.Sub (Fin (2 * F.intermediateFieldFrame))) =
          F.subInProof_46 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - s * b)) (s * b) (2 * F.intermediateFieldFrame)) : A.M.Sub (Fin (2 * F.intermediateFieldFrame))) := by
        rw [subIdentity_286 b _ hbiImpl, inf_comm, SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.hIdentity]
        erw [matrixIdentity_999 (2 * F.intermediateFieldFrame - (s + 1) * b) b ((s + 1) * b) ((s + 1) * b - b) (2 * F.intermediateFieldFrame) (by omega)]
        rw [show 2 * F.intermediateFieldFrame - (s + 1) * b + b = 2 * F.intermediateFieldFrame - ((s + 1) * b - b) by omega, inf_comm]
        exact hSubsetAdjoinIdentity _ (by omega)
      rw [hC, matrixIdentity_1094 _ _ _ (by omega), FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc ℚ b ((s + 1) * b)),
        F.comapSubmoduleIdentity_50 hb finiteIndexInProof_16 hB hfin v hi, (B _).mulIdentity_17 hg b,
        ← matrixIdentity_1094 (M := A.M) (2 * F.intermediateFieldFrame - (s + 1) * b) ((s + 1) * b) (2 * F.intermediateFieldFrame) (by omega) (_ ⊓ _),
        e2, ih (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      ring
  have hfull : ∀ j, j = 2 * F.intermediateFieldFrame →
      F.subInProof_46 b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - j)) j (2 * F.intermediateFieldFrame)) :
        A.M.Sub (Fin (2 * F.intermediateFieldFrame))) = F.subInProof_46 b B v := by
    rintro j rfl
    rw [Nat.sub_self]
    erw [matrixEqOne_109]
    rw [SubmoduleSystem.Sub.matrixEqS, inf_top_eq]
  rw [← hfull _ hm, step _ le_rfl, iccImage,
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h]

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
