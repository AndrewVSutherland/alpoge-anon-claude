module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResSub
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

theorem _root_.ZeroFreeHalfPlane.Field.matrixLeA {R : Type} [CommRing R] {M : SubmoduleSystem R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.arithmeticActionIdentity_14]
  rintro _ ⟨x, hx, rfl⟩
  rw [actIdentity, arithmeticActionEqEval]
  exact A.1.smul_mem c hx

theorem matrixIdentity_577 (ι : 𝓞 L →+* AlgebraicClosureZMod P) (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * matrixInProof_108 h.ω ι κ = matrixInProof_108 h.ω ι κ' * (idealMemAdjoin h.ω t).map (Int.castRingHom (AlgebraicClosureZMod P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : AlgebraicClosureZMod P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, matrixInProof_108, idealMemAdjoin, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem matrixIdentity_790 (ι : 𝓞 L →+* AlgebraicClosureZMod P) (a : 𝓞 L) :
    matrixInProof_108 h.ω ι κ * (idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P)) =
      ι a • matrixInProof_108 h.ω ι κ := by
  rw [← matrixIdentity_577]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (AlgebraicClosureZMod P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [this, Matrix.smul_mul, Matrix.one_mul]

theorem redBound_6 (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P))) ≤
      h.A.red P (h.e κ S) := by
  refine le_trans (h.A.map_red_le_and_rel_le P (idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : intMatrixCast ℚ (idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = idealMemAdjoin h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (toFCast h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact matrixLeA _ _

theorem castRingHomBound_2 {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P))) ≤ X)
    (t : Matrix κ' κ (𝓞 L)) (a : 𝓞 L) :
    (X.map ((idealMemAdjoin h.ω t).map (Int.castRingHom (AlgebraicClosureZMod P)))).map
        ((idealMemAdjoin h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P))) ≤
      X.map ((idealMemAdjoin h.ω t).map (Int.castRingHom (AlgebraicClosureZMod P))) := by
  have hc : (idealMemAdjoin h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P)) *
      (idealMemAdjoin h.ω t).map (Int.castRingHom (AlgebraicClosureZMod P)) =
      (idealMemAdjoin h.ω t).map (Int.castRingHom (AlgebraicClosureZMod P)) *
        (idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← polynomialIdentity_5, ← polynomialIdentity_5, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [SubmoduleSystem.Sub.hIdentity, hc, ← SubmoduleSystem.Sub.hIdentity]
  exact SubmoduleSystem.Sub.monoIdentity _ (hX a)

open Classical in
theorem matrixIdentity_806 (hP : ValuationCondition L P) (s : Finset (𝓞 L →+* AlgebraicClosureZMod P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (AlgebraicClosureZMod P),
      (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = 1 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (AlgebraicClosureZMod P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (linearIndependentGt_2 (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      cardEqFinrank_2 (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let VsImpl : Matrix s s (AlgebraicClosureZMod P) := (Matrix.of fun (ι : s) j => ι.1 (h.ω j)).submatrix id eqv.symm
  have hVs : IsUnit VsImpl := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (AlgebraicClosureZMod P) (AlgebraicClosureZMod P) eqv.symm).toLinearMap (LinearEquiv.ker _)
  have hdetImpl : IsUnit VsImpl.det := (Matrix.isUnit_iff_isUnit_det VsImpl).mp hVs
  have hV : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = VsImpl.submatrix id eqv := by
    ext ι j
    simp [VsImpl]
  refine ⟨VsImpl⁻¹.submatrix eqv id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, Matrix.mul_nonsing_inv _ hdetImpl, Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ hdetImpl,
      Matrix.submatrix_one_equiv]

theorem sumMembership_46 (hP : ValuationCondition L P) (s : Finset (𝓞 L →+* AlgebraicClosureZMod P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((idealMemAdjoin h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P))) ≤ Y) :
    ∑ ι ∈ s, FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) (Y.map (matrixInProof_108 h.ω ι κ')) = FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.matrixIdentity_806 hP s hs
  let hExpEqLeTrans : Matrix (κ' × s) (κ' × h.D) (AlgebraicClosureZMod P) :=
    (1 : Matrix κ' κ' (AlgebraicClosureZMod P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  let BallEvalCondition : Matrix (κ' × h.D) (κ' × s) (AlgebraicClosureZMod P) := (1 : Matrix κ' κ' (AlgebraicClosureZMod P)) ⊗ₖ W
  have hMulIdentity_162 : BallEvalCondition * hExpEqLeTrans = 1 := by
    simp only [BallEvalCondition, hExpEqLeTrans]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have mulLeAdd : ∀ (p : κ' × s) q, hExpEqLeTrans p q = matrixInProof_108 h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [hExpEqLeTrans, matrixInProof_108, hk]
  have hlg : FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) (Y.map hExpEqLeTrans) = FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) Y := by
    refine le_antisymm (FiniteMassSubmoduleSystem.subBound_3 _ _) ?_
    calc FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) Y = FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) ((Y.map hExpEqLeTrans).map BallEvalCondition) := by
          rw [SubmoduleSystem.Sub.hIdentity, hMulIdentity_162, SubmoduleSystem.Sub.matrixEqS]
      _ ≤ _ := FiniteMassSubmoduleSystem.subBound_3 _ _
  have hSumIdentity_23 : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map hExpEqLeTrans = SubmoduleSystem.Sub.pi fun ι : s => Y.map (matrixInProof_108 h.ω ι.1 κ') := by
    apply SubmoduleSystem.Sub.ext
    intro y
    rw [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.submoduleSystemIff]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      rw [SubmoduleSystem.Sub.specIffTop]
      refine ⟨x, hx, ?_⟩
      funext k
      simp only [arithmeticActionEqSum, mulLeAdd]
    · intro hy
      choose xs hxs hxy using fun ι : s => SubmoduleSystem.Sub.specIffTop.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (AlgebraicClosureZMod P) := fun j =>
        (idealMemAdjoin h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (AlgebraicClosureZMod P))
      refine ⟨∑ ι : s, ∑ j, W j ι • arithmeticAction _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact SubmoduleSystem.Sub.iffIffConst.mp (hY (h.ω j)) (SubmoduleSystem.Sub.specIffTop.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have integerInProof_17 : ∀ j (p : κ' × s) q, (hExpEqLeTrans * R j) p q = p.2.1 (h.ω j) * matrixInProof_108 h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.matrixIdentity_790 (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp only [mulLeAdd, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, arithmeticAction _ hExpEqLeTrans (arithmeticAction _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • arithmeticAction _ (matrixInProof_108 h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [arithmeticActionIdentity_4, arithmeticActionEqSum, arithmeticActionEqSum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [integerInProof_17, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp only [← Finset.sum_smul, hSumIdentity_23, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, FiniteMassSubmoduleSystem.submoduleSystemEqSum]
  exact (Finset.sum_coe_sort s fun ι => FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) (Y.map (matrixInProof_108 h.ω ι κ'))).symm

theorem sumMembership_16 (hP : ValuationCondition L P) (s : Finset (𝓞 L →+* AlgebraicClosureZMod P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) ((h.resSub ι S).map (t.map ι)) =
      FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((idealMemAdjoin h.ω t).map (Int.castRingHom (AlgebraicClosureZMod P)))) := by
  have hY := h.castRingHomBound_2 (P := P) (h.redBound_6 (P := P) S) t
  rw [← h.sumMembership_46 hP s hs _ hY]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold resSub
  rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, matrixIdentity_577]

theorem resResSub_2 (ι ι' : 𝓞 L →+* AlgebraicClosureZMod P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) ((h.resSub ι' S).map (t.map ι')) =
      FiniteMassSubmoduleSystem.rank (M := (h.A.res P).M) ((h.resSub ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (AlgebraicClosureZMod P) (P : ℕ) := ExpChar.prime P.2
  have hfr : ∀ x : AlgebraicClosureZMod P, x ^ (P : ℕ) = frobenius (AlgebraicClosureZMod P) (P : ℕ) x := fun x => by rw [frobenius_def]
  have e1 : t.map ι' = (t.map ι).map (frobenius (AlgebraicClosureZMod P) (P : ℕ)) := by
    ext i j
    simp [hι, hfr]
  have e2 : matrixInProof_108 h.ω ι' κ = (matrixInProof_108 h.ω ι κ).map (frobenius (AlgebraicClosureZMod P) (P : ℕ)) := by
    ext k p
    simp only [matrixInProof_108, Matrix.map_apply]
    split_ifs <;> simp [hι, hfr]
  have key : t.map ι' * matrixInProof_108 h.ω ι' κ = (t.map ι * matrixInProof_108 h.ω ι κ).map fun x => x ^ (P : ℕ) := by
    rw [e1, e2, ← Matrix.map_mul]
    congr 1
  unfold resSub
  rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, key]
  exact h.frob P _ _

end Ext

end ZeroFreeHalfPlane.Field
