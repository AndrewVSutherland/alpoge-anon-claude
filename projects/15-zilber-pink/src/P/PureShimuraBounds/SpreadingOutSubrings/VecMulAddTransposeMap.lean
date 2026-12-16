import P.PureShimuraBounds.SpreadingOutSubrings.ReduceOptionConsOfSomeReduceOption

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.C.SupMonoMaxSizeTheory
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory
open GradedRingModels (subgroupInProof AlgebraicNumbersImpl SubgroupMatRangeMatData)
open M (inlEqPow modelInProof_2 ModelElimCondition submoduleAddSubmonoid SubringMatrixCondition_5)
theorem aevalIdentity_145 {s : Sc} {j k : ℕ} {α β γ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℂ γ] {a : α} {u : β} (r1 : SubringMatrixCondition_5 s.F) (f : β → γ)
    [h : MvPolynomialCarrier_3 ℂ s (fun p : (α × β) × ℂ => f p.1.2) j] (hu : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a u) (l : j + 2 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) a (f u) := fun x =>
  isAlgClosedIsLocalRing r1 (fun u t => t - LstSubgroupCondition.e (K := ℂ) (f u) x) (h := valuationSubringInProof.intermediateFieldGt (i := j) (j := j) (h := valuationSubringInProof.snd (h := valuationSubringInProof.id' (h := ⟨h.p.c⟩))) (h' := ⟨h.p.c, K.P.co h.p.h x⟩))
    hu (sub_self _) ⟨LstSubgroupCondition.e (K := ℂ) (f u) x + 1, by simp⟩ (by omega) ()
theorem tj {A : Type} [CommRing A] {N n : ℕ} {P : RangeIsAlgClosedCondition A N n} (ok : P.SubringLamCondition) (i : Fin n) (r : MatrixMvPolynomialCondition N A) :
    (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) = (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i +
      (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := Matrix.ext fun j => congrFun <| by
  have a : P.d i ∘ (r ᵥ* P.c j) = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) := funext fun k => by
    simp [vecMul, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
  have b : (P.Γ i)ᵀ j ᵥ* (of fun j => r ᵥ* P.c j) = r ᵥ* continuousInProof_2 P.c ((P.Γ i)ᵀ j) := funext fun k => by
    simp only [vecMul, dotProduct, continuousInProof_2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum, mul_left_comm (r _)]
    exact Finset.sum_comm
  change (_ + _) ᵥ* P.c j = P.d i ∘ (r ᵥ* P.c j) + (r ᵥ* P.c j) ᵥ* P.Γ i + (P.Γ i)ᵀ j ᵥ* of fun j => r ᵥ* P.c j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.aevalEqPolynomial i j), vecMul_add, vecMul_add]
  abel
theorem wIdentity_53 {n : ℕ} : ∀ w : List (Fin n), w.length ≤ 3 → ∃ u, ∀ b, derivMemW (u, b) = w := fun
  | [], _ => ⟨![none, none, none], fun _ => rfl⟩
  | [i], _ => ⟨![some i, none, none], fun _ => rfl⟩
  | [i, j], _ => ⟨![some i, some j, none], fun _ => rfl⟩
  | [i, j, k], _ => ⟨![some i, some j, some k], fun _ => rfl⟩
variable {F : ℕ → ℕ} {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R n N : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem algebraMapAlgebraicNumbers_5 (m0 : modelInProof_2 m R) {f} (h : submoduleAddSubmonoid m R f) (x) : SubmoduleMatrixCondition ℂ (A 1 R) (inlEqPow m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := h
  exact rangeIffLeTrans m0.1 m0.2.1 (P := map (algebraMap AlgebraicNumbersImpl ℂ) P) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun α => by
    rw [coeff_map]; exact K.P.algebraMapIff_2 _ (p.2 α)⟩ (matrixMvPolynomial_4 (subringInProof_14 (Int.ofNat_le.2 (K.P.starIdentity m0.1 (k := 1))) (K.P.starIdentity m0.1))) (by simp)
      (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)

theorem computableGtTail (g : submoduleCompletion F) (r1 : SubringMatrixCondition_5 F) (en : M.GeneralPositionMatrixCondition F) (fractionRingAlgebraMap : AlgebraicIndependentAdjoinCondition_2 F) (mvPolynomialIff : NumberFieldValuationSubringCondition_2 F) (kl : TraceCondition) {D : Dt} {o : SubgroupMatRangeMatData T D} {K : GaloisActionOnPoints.HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {ψ}
    {a₀ a : subalgebraInProof_5 m n} {c₀ c : IntegralLieConnections.LstSubgroupCondition μ n} {L : Subring T.F} {P : RangeIsAlgClosedCondition L N n} {𝓔 e e' f} {v v' : List (Fin n)}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ms : ModelElimCondition m R) (prodEqZero : FrameCastCondition μ o m ψ) (gp : subgroupInProof_4 ξ ε)
    (h₀ : ∀ b, ψ (a₀.t b) = c₀.t b ∧ ∀ f, ψ (a₀.d b f) = c₀.δ b (ψ f)) (h : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f))
    (i₀ : a₀.subalgebraInProof ξ) (ia : a.subalgebraInProof ξ) (hN : N ≤ R) (ok : P.SubringLamCondition) (hs : a₀.SrcCompatAevalIffTgtData P) (re : Real c₀ P (ψ.comp L.subtype) 𝓔)
    (hw : ∀ i, List.length (w i) ≤ 2 ∧ P.supportMemIdeal (w i) (b i) = Pi.single i 1) (rj : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (of fun (u : submoduleInProof_6 n) k => ε (P.supportMemIdeal (derivMemW u) u.2 k)))
    (l : v.length ≤ 3) (l' : v'.length ≤ 3) (hf : ψ f = cardEqT c v e v' e') (pMemIdeal : subringMvPolynomial_3 R m a (fun _ => True) f) :
    subringMvPolynomial_3 (F^[50] R) m a (submoduleAddSubmonoid m (F^[50] R)) f := by
  obtain ⟨s, rfl, matrixInProof_54, a2, a1, hMulLeMulOfNonnegRightIdentity⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.mvPolynomialInProof_3 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ A 1 R ≤ s.mvPolynomialInProof_3 1 ∧ s.mvPolynomialInProof_3 50 = F^[50] R :=
    ⟨monoMvPolynomial g ms.1.1, rfl, fun _ => (monoMvPolynomial g ms.1.1).up (i := 0), powBoundInProof_5 g (n := 1) (by omega), powBoundInProof_5 g (n := 1) (by omega) R, rfl⟩
  obtain ⟨d, d1, Φ, d2, -, d3, mulLePow⟩ := pMemIdeal
  obtain ⟨p, hp⟩ := wIdentity_53 v l
  obtain ⟨p', hp'⟩ := wIdentity_53 v' l'
  obtain ⟨η, he, hε⟩ := existsIsFractionRingLiftAlgebraMap gp
  obtain ⟨k1Impl, k2Impl⟩ := kl D K μ n c₀ N L P _ 𝓔 re
  have := mulIdentity.mk (ms.1.2.1.trans (matrixInProof_54 0))
  have := mulIdentity.mk (a.hn.trans_le (ms.1.2.2.2.1.trans (matrixInProof_54 0)))
  have := mulIdentity.mk (hN.trans (matrixInProof_54 0))
  have := mulIdentity.mk (d1.trans (matrixInProof_54 0))
  have en := fun k => en T m _ (modelInProof_7 ms.1 (matrixInProof_54 k))
  let φ := ε.comp L.subtype
  have fromRowsEqMul : ∀ w b, w.length ≤ 3 → ∀ k, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) (inlEqPow m ξ) fun i => φ (P.supportMemIdeal w b i) := fun w b q k => by
    obtain ⟨u, q⟩ := wIdentity_53 w q
    rw [← q b]; exact impAevalIff (fun j => rj ((u, b), j)) (matrixInProof_54 k)
  have hMvPolynomialEqRec : ∀ i k, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) (inlEqPow m ξ) ((P.Γ i).map φ) := fun i k => recInProof_5 fun r => by
    have := fromRowsEqMul (i :: w r) (b r) (Nat.succ_le_succ (hw r).1) k
    rwa [show P.supportMemIdeal (i :: w r) (b r) = P.Γ i r from Eq.trans (congrArg (fun x => P.d i ∘ x + x ᵥ* P.Γ i) (hw r).2) (funext fun j => by
      simp [Pi.single_apply, apply_ite (P.d i)])] at this
  have aevalLeMul : ∀ k i (x : L), SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) (inlEqPow m ξ) (ε x) → SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) (inlEqPow m ξ) (ε (P.d i x)) := fun k i x q => by
    rw [(hs i).2, s.succImpl]; exact fractionRingAlgebraMap T m _ (modelInProof_7 ms.1 (matrixInProof_54 k)) ξ ε gp n a₀ i x i₀ q
  have tt : ∀ w b, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (2 * List.length w + 26)) (inlEqPow m ξ) ((of fun j => P.supportMemIdeal w b ᵥ* P.c j).map φ) := fun w b => by
    induction w with
    | nil =>
      convert aevalIdentity_145 r1 (fun (q : (Fin n → Fin N → ℂ) × (Fin n → Fin N → ℂ)) => of fun j k => ∑ i, (q.1 i k * q.2 i j - q.1 i j * q.2 i k))
        (recInProof_6 (recInProof_5 fun i => fromRowsEqMul [] i (by simp) 25) (recInProof_5 fun i => fromRowsEqMul [i] b (by simp) 25)) using 1
      exact Matrix.ext fun j k => (congrArg φ ((ψ.injective.comp Subtype.val_injective) (k2Impl b j k))).trans (by
        simp only [map_sum, map_sub, map_mul]; rfl)
    | cons i w ih =>
      rw [show P.supportMemIdeal (i :: w) b = P.d i ∘ P.supportMemIdeal w b + P.supportMemIdeal w b ᵥ* P.Γ i from rfl, tj ok]
      generalize (of fun j => P.supportMemIdeal w b ᵥ* P.c j) = t at ih ⊢
      have u : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (2 * w.length + 26 + 1)) (inlEqPow m ξ) ((t.map (P.d i)).map φ) := fun p => aevalLeMul _ i (t p.1 p.2.1) (fun _ => ih p) ()
      rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul, transpose_map]
      have := aevalIdentity_145 r1 (fun q : FlipCondition N ℂ × FlipCondition N ℂ × FlipCondition N ℂ => q.1 + q.2.1 * q.2.2 + q.2.2ᵀ * q.2.1) (recInProof_6 u (recInProof_6 (impAevalIff ih s.up) (hMvPolynomialEqRec i _)))
      dsimp only at this
      exact impAevalIff this (s.up (by rw [List.length_cons]; omega))
  have algebraMapIdentity_3 : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 30) (inlEqPow m ξ) fun j => (P.c j).map φ := recInProof_5 fun j => recInProof_5 fun i => by
    have := impAevalIff (tt (w i) (b i)) (s.up (j := 30) (by have := (hw i).1; omega))
    simp only [(hw i).2, single_one_vecMul] at this
    exact fun k => this (j, k)
  obtain ⟨Y, y1Impl, y2⟩ : ∃ Y : FlipCondition N T.F, (of fun i j => ((P.c i * P.c j).trace : T.F)) * Y = 1 ∧ 𝓔 * (isKillingDistinct D.L μ.M)⁻¹ * 𝓔ᵀ = Y.map ψ := by
    have u := mul_nonsing_inv (of fun i j => ((P.c i * P.c j).trace : T.F)) (Ne.isUnit fun z => (isUnit_det_of_left_inverse k1Impl).ne_zero
      (((congrArg ψ z).symm.trans (ψ.map_det _)).symm.trans (map_zero ψ)))
    exact ⟨_, u, left_inv_eq_right_inv k1Impl ((map_mul ψ.mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _)))⟩
  have algebraMapTrace : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 33) (inlEqPow m ξ) (Y.map ε) := recInProof_5 fun i => recInProof_5 fun j => filterUpwardsCastInv r1 a2 (k := 31) (fun i j => by
    convert aevalIdentity_145 r1 (fun q : Fin N → FlipCondition N ℂ => (q i * q j).trace) algebraMapIdentity_3 using 1
    exact (AddMonoidHom.map_trace φ _).trans (congrArg _ Matrix.map_mul)) ((map_mul ε.mapMatrix _ _).symm.trans ((congrArg _ y1Impl).trans (map_one _))) i j
  have q1Impl : matrixInProof_3.idealEqFinrank (o.mat 1) = 1 := (congrArg _ (map_one _)).trans (map_one (Rat.castHom ℂ).mapMatrix)
  obtain ⟨κ, t1, -, t2⟩ := mvPolynomialIff T m _ (modelInProof_7 ms.1 (matrixInProof_54 10)) ξ ε gp D o K μ ψ n a₀ a c₀ c 1 .refl prodEqZero
    (fun b => ⟨(h₀ b).1, (h b).1, fun f => ⟨(h₀ b).2 f, (h b).2 f⟩⟩) (fun x => ⟨fun y => by rw [q1Impl, one_mulVec]; rfl, fun y _ => by
      rw [map_one, PureShimura.L.matrixEqOne, one_mulVec]; exact ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun j => by rw [inv_one, map_one]; exact s.succImpl 9 ▸ (en 9 _).1 ξ gp.1 (exactsInProof_3 j)) i₀ ia
  obtain ⟨X, hX⟩ : ∃ X, X = of κ * of fun (u : submoduleInProof_6 n) k => (P.supportMemIdeal (derivMemW u) u.2 k : T.F) := ⟨_, rfl⟩
  have t3Impl : ∀ u, c.row (derivMemW u) u.2 = (X.map ψ * 𝓔) u := fun u => by
    have := t2 u
    rw [q1Impl, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
    rw [hX, Matrix.map_mul, Matrix.mul_assoc]
    exact this.trans (funext fun k => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun u _ => congrArg _ (congrFun (rowIdentity_3 re _ _) k).symm))
  have univPiFinset : f = (X * Y * Xᵀ) (p, e) (p', e') := ψ.injective (by
    rw [hf, cardEqT, ← hp e, ← hp' e', t3Impl (p, e), t3Impl (p', e'), dotProduct_mulVec]
    refine congrFun₂ (show X.map ψ * 𝓔 * (isKillingDistinct D.L μ.M)⁻¹ * (X.map ψ * 𝓔)ᵀ = (X * Y * Xᵀ).map ψ from ?_) (p, e) (p', e')
    simp only [Matrix.map_mul, transpose_map, ← y2, transpose_mul, Matrix.mul_assoc])
  have ltOfLeOfNeSubAddCancel : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 34) (inlEqPow m ξ) (ε f) := by
    convert aevalIdentity_145 r1 (fun q : Matrix (submoduleInProof_6 n) (submoduleInProof_6 n) ℂ × Matrix (submoduleInProof_6 n) (Fin N) ℂ × FlipCondition N ℂ => (q.1 * q.2.1 * q.2.2 * (q.1 * q.2.1)ᵀ) (p, e) (p', e'))
      (recInProof_6 (u := (of κ).map ε) (impAevalIff t1 ((s.succImpl 10).ge.trans s.up)) (recInProof_6 (impAevalIff rj (matrixInProof_54 33)) algebraMapTrace)) using 1
    refine (congrArg ε univPiFinset).trans (congrFun₂ (show (X * Y * Xᵀ).map ε = _ from ?_) _ _)
    simp only [hX, Matrix.map_mul, transpose_map]; rfl
  have powBoundInProof_10 : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 35) (inlEqPow m ξ) (T.ev ξ Φ) := by
    rw [← he, ← mulLePow, map_mul η, map_pow η, he, hε, map_mul (T.ev ξ)]
    have := aevalIdentity_145 r1 (fun q : ℂ × ℂ × ℂ => q.1 * (q.2.1 * q.2.2) ^ d) (recInProof_6 ltOfLeOfNeSubAddCancel (recInProof_6 (exactsInProof_3 (z := inlEqPow m ξ) (a.I 0))
      (impAevalIff (algebraMapAlgebraicNumbers_5 ms.1 (ms.2 a.I) ξ) (a1.trans s.up))))
    exact this
  have := mulIdentity.mk (ms.1.2.2.2.1.trans (matrixInProof_54 0))
  have := mulIdentity.mk (ms.1.2.2.2.2.1.trans (matrixInProof_54 0))
  exact ⟨d, d1.trans ((matrixInProof_54 50).trans_eq hMulLeMulOfNonnegRightIdentity), Φ, d2, (((en 36 Φ).2 (s.succImpl 35 ▸ (en 35 Φ).1 ξ gp.1 powBoundInProof_10)).2.2.1 _ (subgroupEquivEval s _ _) d3 d2).imp fun _ q =>
    ⟨matrixInProof_46 q.1 ((s.succImpl 36).ge.trans (s.up.trans_eq hMulLeMulOfNonnegRightIdentity)), q.2⟩, d3, mulLePow⟩

end PureShimuraBounds.C.SupMonoMaxSizeTheory
