module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem ClosedImpl BinaryForms ArithmeticGaussianGeometry

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := monomialRow (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := polyMulMatrix X n n

theorem depIdentity_2 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by
  simp [monomialRow]
theorem addIdentity_216 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    polyMulMatrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [polyMulMatrix, ← pow_succ', coeff_X_pow]
theorem matrixIdentity_116 (u : ℤ) (e : ℕ) : intMatrixCast ℚ (ev u e) = monomialRow ((u : ℚ), 1) e := by
  ext k i
  simp [intMatrixCast, monomialRow]
theorem shiftIdentity_3 (n : ℕ) : intMatrixCast ℚ (shift n) = polyMulMatrix X n n := by
  ext r i
  simp [intMatrixCast, addIdentity_216, apply_ite]
theorem truncIdentity_2 (n e : ℕ) : intMatrixCast ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [intMatrixCast, trunc, apply_ite]
private theorem sumEqPow_24 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem uDvdSub (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa [monomialRow] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem powDvdTrunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert sumEqPow_24 u n i using 2
  · simp [monomialRow]
  · simp [monomialRow, Matrix.mul_apply, trunc]
theorem powDvdMatrix (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert sumEqPow_24 u n (i + 1) using 1
  simp [monomialRow, Matrix.mul_apply, addIdentity_216, mul_sub, pow_succ, Matrix.intCast_apply]
theorem univLeZ {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).comap (matrixInProof_76 R fun _ : Unit => j)).map c ≤ Z := by
  refine SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  have hsum : arithmeticAction M.W c x = ∑ j, arithmeticAction M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ => x j) := by
    funext k
    simp [arithmeticActionEqSum, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ => SubmoduleSystem.Sub.iffIffConst.1 (h j) (SubmoduleSystem.Sub.specIffTop.2
    ⟨_, SubmoduleSystem.Sub.comapSubmoduleIff_4.1 (SubmoduleSystem.Sub.infIff.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem addBound_108 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (piSubspace fun j : Fin n => U (j + (i + 1))).map (polyMulMatrix X n n) ≤
      piSubspace fun j : Fin n => U (j + i) := by
  rw [SubmoduleSystem.Sub.xMembership_4]
  rintro _ ⟨x, hx, rfl⟩
  refine (BinaryForms.iffEquivIdentity _ _).2 fun j => ?_
  simp only [arithmeticActionEqSum, addIdentity_216, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (BinaryForms.iffEquivIdentity _ x).1 hx ⟨r, by omega⟩

variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padicValIntIdentity_2 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem relBound_16 (Γ : A.M.Sub (Fin e))
    (hlg : FiniteMassSubmoduleSystem.rank (rationalImage (ev u e) Γ) = FiniteMassSubmoduleSystem.rank (rationalImage (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.realize ℓ (rationalImage (ev u e) Γ)) ((A.realize ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.scale (n * padicValInt ℓ u) (A.realize ℓ (rationalImage (ev u e) Γ))) ≤
      n * A.localImageDefectENNReal ℓ (ev 0 e) Γ := by
  have hΓ := (A.isPure_and_localRank_eq_rank ℓ Γ).1
  have hI := A.isPure_and_localRank_eq_rank ℓ (rationalImage (ev u e) Γ)
  have h0 := A.isPure_and_localRank_eq_rank ℓ (rationalImage (ev 0 e) Γ)
  refine (relBound_18 hI.1.1 ((A.pl ℓ).T.map_mem_C _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [relIdentity_28 hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.map_realize_le ℓ _ _) (A.map_realize_le ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (padicValIntBound (A.subgroupEquivProd ℓ) hu (uDvdSub u) hΓ.2.1) le_sup_right)
      (sup_le (padicValIntBound (A.subgroupEquivProd ℓ) hu (fun k i => dvd_sub_comm.1 (uDvdSub u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact MeasuredSubmoduleSystem.relBound _ _ le_sup_left
theorem grpOverBound {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hJImpl : rationalImage (trunc ℤ n e) Γ ≤ H) :
    (A.realize ℓ Γ).map (ev u e) ≤ (A.realize ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.scale (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := padicValIntBound (A.subgroupEquivProd ℓ) (pow_ne_zero n hu) (powDvdTrunc u n)
    (A.isPure_and_localRank_eq_rank ℓ Γ).1.2.1
  rw [padicValIntIdentity_2, ← SubmoduleSystem.Sub.hIdentity] at h
  exact h.trans (sup_le_sup_right (SubmoduleSystem.Sub.monoIdentity _
    ((A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone hJImpl))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (hRingHomIdentity_2 : ∀ i : ℕ, (A.pl ℓ).T.scale (i * padicValInt ℓ u) (A.realize ℓ (U i)) ≤ 𝔫)
include mono top hRingHomIdentity_2
theorem relLeENNReal_3 {H : A.M.Sub (Fin n)} (hN : rationalImage (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.realize ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank (M := A.M) (H ⊓ piSubspace fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ piSubspace fun j : Fin n => U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, BinaryForms.subEqTop]
  have h₀ : A.realize ℓ (F 0) ≤ 𝔫.comap (ev u n) := by
    rw [← SubmoduleSystem.Sub.comapSubmoduleIff_3]
    refine (SubmoduleSystem.Sub.monoIdentity _ ((A.realize ℓ).monotone inf_le_right)).trans ?_
    rw [grpOverEqUniv]
    refine univLeZ _ _ fun j => ?_
    rw [depIdentity_2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1 _ (pow_ne_zero _ hu), padicValIntIdentity_2]
    exact hRingHomIdentity_2 j
  have hstepImpl (i : ℕ) : (A.pl ℓ).T.scale (padicValInt ℓ u) (A.realize ℓ (F (i + 1))) ≤
      A.realize ℓ (F i) ⊔ 𝔫.comap (ev u n) := by
    rw [← A.map_smul_eq_scale_padicValInt ℓ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (addBound_21 _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone ?_)
      rw [shiftIdentity_3]
      refine (SubmoduleSystem.Sub.leInfInfLeLeftLe _ _ _).trans (inf_le_inf ?_ (addBound_108 U n i))
      simpa only [rationalImage, shiftIdentity_3] using hN
    ·
      rw [← SubmoduleSystem.Sub.comapSubmoduleIff_3, SubmoduleSystem.Sub.hIdentity]
      refine (padicValIntBound (A.subgroupEquivProd ℓ) (pow_ne_zero n hu) (t' := 0)
        (powDvdMatrix u) (A.isPure_and_localRank_eq_rank ℓ _).1.2.1).trans ?_
      rw [SubmoduleSystem.Sub.matrixEqBot, bot_sup_eq, padicValIntIdentity_2]
      simpa only [top, ArithmeticGaussianGeometry.subIdentity_2] using hRingHomIdentity_2 n
  have key := relLeENNReal_4 (H := fun i => A.realize ℓ (F i)) (fun i => (A.isPure_and_localRank_eq_rank ℓ _).1)
    (fun i => (A.realize ℓ).monotone (inf_le_inf_left H (BinaryForms.subTopUniqueLe fun j => mono (by omega))))
    h₀ (Nat.cast_nonneg _) hstepImpl n
  simp only [hFn, (A.isPure_and_localRank_eq_rank ℓ _).2] at key
  rwa [MeasuredSubmoduleSystem.relIdentity_6]
theorem relGrpOver_7 {Γ : A.M.Sub (Fin e)}
    (hlg : FiniteMassSubmoduleSystem.rank (rationalImage (ev u e) Γ) = FiniteMassSubmoduleSystem.rank (rationalImage (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (hJImpl : rationalImage (trunc ℤ n e) Γ ≤ H) (hN : rationalImage (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.realize ℓ (rationalImage (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank (M := A.M) (H ⊓ piSubspace fun j : Fin n => U j)) ≤
      n * A.localImageDefectENNReal ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank H) := by
  have hI := A.isPure_and_localRank_eq_rank ℓ (rationalImage (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.realize ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.scale (n * padicValInt ℓ u) (A.realize ℓ (rationalImage (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.realize ℓ H).map (ev u n)) 𝔫 := by
    refine (MeasuredSubmoduleSystem.relBound_3 _ (sup_le ((grpOverBound ℓ hu hJImpl).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((ClosedSubmoduleSystem.monotoneInProof _ hI.1.1 ClosedSubmoduleSystem.hSSIdentityMem).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, MeasuredSubmoduleSystem.relIdentity_9 _ (by simpa only [top, ArithmeticGaussianGeometry.subIdentity_2] using hRingHomIdentity_2 n)]
  refine le_trans ?_ (add_le_add (relBound_16 ℓ hu Γ hlg n) (relLeENNReal_3 ℓ hu mono top hRingHomIdentity_2 hN))
  rw [← add_assoc]
  gcongr
  exact (MeasuredSubmoduleSystem.relBound_2 _ _ _ _).trans (add_le_add le_rfl hrel)

end ArithmeticProofFramework.PadicValIntPureTheory
