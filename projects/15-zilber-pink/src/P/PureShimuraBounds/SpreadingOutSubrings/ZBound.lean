import P.PureShimuraBounds.SpreadingOutSubrings.SingleOneVecMulVecMulOne
import P.PureShimuraBounds.SpreadingOutSubrings.RingHomEqCoeff

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.C.IsJacobsonRingMaxSizeTheory
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory PureShimuraBounds.K.P
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData AlgebraicNumbersImpl)
open matrixInProof_3 (DepTauCardDepData idealEqFinrank)
open M (inlEqPow modelInProof_2 SubringMatrixCondition_5 submoduleAddSubmonoid GeneralPositionImpl CardAlgebraicIndependentCondition GeneralPositionMatrixCondition)
variable {F : ℕ → ℕ} (g : submoduleCompletion F) (r1 : SubringMatrixCondition_5 F) {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R n : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
include g in
theorem leSupMemUnivLe (k : ℕ) (l : k ≤ 9 := by omega) (x : ℕ) : A k x ≤ F x := powBoundInProof_5 g (n := 1) l x
theorem subalgebraInProof_70 (h : GeneralPositionImpl ξ) {a : subalgebraInProof_5 m n} (e : ∃ x, a.subalgebraInProof x) : a.subalgebraInProof ξ := fun z => e.elim fun x u => u (by
  rw [h (z.trans (map_zero _).symm), map_zero])
variable (ms : M.ModelElimCondition m R) (p : subgroupInProof_4 ξ ε) {a : subalgebraInProof_5 m n}
include r1 p
theorem mvPolynomialMulIdentity (i : a.subalgebraInProof ξ) {f : T.F} {Φ : T.R} {e k : ℕ} (l : e ≤ F R) (q : T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ)
    (l' : 20 ≤ k := by omega) : (SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 k) (inlEqPow m ξ) (T.ev ξ Φ) → SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 (k + 1)) (inlEqPow m ξ) (ε f)) ∧
      (SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 k) (inlEqPow m ξ) (ε f) → SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 (k + 1)) (inlEqPow m ξ) (T.ev ξ Φ)) := by
  have : mulIdentity (monoMvPolynomial g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) e 1 := ⟨l⟩
  have u : ∀ {x}, submoduleAddSubmonoid m R x → SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 k) (inlEqPow m ξ) (T.ev ξ x) := fun h =>
    mvPolynomialRec (i := 1) (impAevalIff (mvPolynomialAlgebraMap_8 ms.1 h ξ) (leSupMemUnivLe g 1 (by omega) R))
  have : mulIdentity (monoMvPolynomial g ms.1.1) (contDiffAtEqFderiv ℂ (m.κ → ℂ)) 1 := ⟨subgroupEquivEval _ _ _⟩
  have o := pMemIdeal p q
  have i' : T.ev ξ (m.z (a.I 0) * m.J a.I) ≠ 0 := i
  rw [map_mul] at o i'
  exact natDegreeBound (s := monoMvPolynomial g ms.1.1) r1 o i' (u (matrixIdentity_256 ms.1 (a.I 0))) (u (ms.2 a.I)) l'
theorem mvPolynomialInProof_955 (kl : TraceCondition) (fractionRingAlgebraMap : AlgebraicIndependentAdjoinCondition_2 F) {D : Dt} {K : GaloisActionOnPoints.HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {ψ : T.F →+* μ.M} {c : IntegralLieConnections.LstSubgroupCondition μ n} (i : a.subalgebraInProof ξ) {N : ℕ} (l : N ≤ R)
    (γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = cardEqT c w b w' b' ∧ SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 30) (inlEqPow m ξ) (ε f))
    {L : Subring T.F} {P : RangeIsAlgClosedCondition L N n} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ok : P.SubringLamCondition) (hs : a.SrcCompatAevalIffTgtData P)
    (re : Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i))) (bs : ∀ i, (w i).length ≤ 2 ∧ P.supportMemIdeal (w i) (b i) = Pi.single i 1) :
    (∀ u e i, u.length ≤ 3 → SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 32) (inlEqPow m ξ) (ε (P.supportMemIdeal u e i))) ∧
      (∀ i j k, SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 32) (inlEqPow m ξ) (ε (P.Γ i j k))) ∧ ∀ j i k, SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 37) (inlEqPow m ξ) (ε (P.c j i k)) := by
  have : mulIdentity (monoMvPolynomial g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) (contDiffAtEqFderiv ℂ (m.κ → ℂ)) 1 := ⟨subgroupEquivEval _ _ _⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) N 0 := ⟨l⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) n 0 := ⟨a.hn.trans_le ms.1.2.2.2.1⟩
  have := ForAllDataInProof.intermediateFieldInProof_11.monoMvPolynomial g ms.1.1
  obtain ⟨k1Impl, k2Impl⟩ := kl D K μ n c N L P _ _ re
  have expLeNorm := fun i => (bs i).1.trans (Nat.le_succ 2)
  choose γ h1 h2 using fun u e (h : List.length u ≤ 3) j => γ u e (w j) (b j) h (expLeNorm j)
  have y : (of fun i j => γ (w i) (b i) (expLeNorm i) j) * (of fun i j => ((P.c i * P.c j).trace : T.F)) = 1 :=
    Matrix.map_injective ψ.injective (by
      show Matrix.map _ ψ = Matrix.map _ ψ
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ), ← k1Impl]
      exact congrArg (· * _) (Matrix.ext fun i j => (h1 _ _ _ _).trans (ofApplyEqRange c w w b b i j).symm))
  have y' := congrArg (Matrix.map · ε) y
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero ε) (map_one ε)] at y'
  have hj : ∀ u e i, u.length ≤ 3 → SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 32) (inlEqPow m ξ) (ε (P.supportMemIdeal u e i)) := fun u e i h =>
    bindEqAdd (s := monoMvPolynomial g ms.1.1) r1 (leSupMemUnivLe g 2) (r := fun i => ε (P.supportMemIdeal u e i)) (v := fun j => ε (γ u e h j)) (funext fun j => by
      have : ∑ i, (P.supportMemIdeal u e i : T.F) * γ (w i) (b i) (expLeNorm i) j = γ u e h j := ψ.injective (by
        rw [h1, cardEqT, ← rowIdentity_3 re, ← dotProduct_mulVec]
        simp only [map_sum, map_mul, h1]
        rfl)
      rw [← this]
      simp only [map_sum, map_mul]
      rfl) y' (fun i j => h2 _ _ _ _) (fun j => h2 _ _ _ _) i
  refine ⟨hj, singleIdentity_5 (s := monoMvPolynomial g ms.1.1) r1 ok (ε.comp L.subtype) bs (fun k j x h => ?_) hj fun b j k =>
    (ψ.injective.comp Subtype.val_injective) (k2Impl b j k)⟩
  rw [Sc.succImpl, RingHom.comp_apply, Subring.subtype_apply, (hs j).2]
  exact fractionRingAlgebraMap T m _ (modelInProof_7 ms.1 ((monoMvPolynomial g ms.1.1).up (i := 0))) ξ ε p n a j x i h
omit p
include g
theorem zBound_2 (fr : SubringAddSubgroupCondition) (gb : SubtypeRowCondition) (kl : TraceCondition) (no : CardAlgebraicIndependentCondition F) (en : GeneralPositionMatrixCondition F) (fractionRingAlgebraMap : AlgebraicIndependentAdjoinCondition_2 F) (mulIdentity_5 : OneCoreCondition F) (j1Impl : SubmonoidAlgebraicNumbersCondition F) : AlgebraicNumbersSubringCondition (casesZero F) :=
    fun T D o C m is R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero ex hc hr l H ν 𝒬 sh w b hw Q hQ e => by
  have ms := smImpl.2.1
  obtain ⟨f, ⟨e', he, Φ, fx, -, dg, q⟩, hf⟩ := mulIdentity_5.2 T D o C m is R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero ex hc hr l H ν 𝒬 sh w b hw Q hQ e
  refine ⟨f, ⟨e', he.trans ((monoMvPolynomial g ms.1.1).up (i := 1) (j := 99)), Φ, fx, ?_, dg, q⟩, hf⟩
  obtain ⟨ξ, genIdentity⟩ := (no T m R ms.1).2.1
  obtain ⟨ε, p⟩ := mvPolynomialIdentity_8 genIdentity
  have i := subalgebraInProof_70 genIdentity ex
  have r := hr ξ i
  have up := fun k => modelInProof_7 ms.1 ((monoMvPolynomial g ms.1.1).up (i := 0) (j := k))
  have γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = cardEqT c w b w' b' ∧ SubmoduleMatrixCondition ℂ ((monoMvPolynomial g ms.1.1).mvPolynomialInProof_3 30) (inlEqPow m ξ) (ε f) :=
    fun w b w' b' h h' => by
      obtain ⟨f, h, e, he, Φ, -, sp, -, q⟩ := j1Impl T D o C m is R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero ex hc hr w b w' b' h h'
      exact ⟨f, h, (mvPolynomialMulIdentity g r1 ms p i he q).1 (mvPolynomialRec (i := 2) (impAevalIff (mvPolynomialAlgebraMap_8 (up 1) sp ξ) (leSupMemUnivLe g 1 (by omega) _)))⟩
  obtain ⟨P, w₀, b₀, ok, hs, re, -, bs⟩ := gb T D o m K μ ψ _ a c ξ (subringInProof_95 T m.Γ ξ) prodEqZero hc hr i (fun _ => Iff.rfl) s E₀ coeffEqSign
  have cs := (mvPolynomialInProof_955 g r1 ms p kl fractionRingAlgebraMap i sh.sz.1.1 γ ok hs re fun i => ⟨(bs i).1, (bs i).2.1⟩).2.2
  have polynomialMvPolynomial_3 := fun f => (prodEqZero.val ξ f _).1 (p.2 f)
  obtain ⟨-, ⟨g₀, k, mk, gi, matrixValuationSubring⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh.tosubmoduleInProof_7 coeffEqSign K μ c _ P _ _ _ (ε.comp (Subring.subtype _)) ok re r fun f => polynomialMvPolynomial_3 f
  obtain ⟨⟨c₀, lieLeNorm⟩, ⟨𝒟, i2Impl⟩, -⟩ := sh.inv
  replace lieLeNorm := fun g => (lieLeNorm ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c₀.factorial_ne_zero)⟩ g).1
  have ev : ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), SubringMatrixCondition_7 μ (o.pr ξ) (of fun i => c.row (w i) (b i))
    ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ))) := fun w b i j => ⟨monomialMemK r _ _ _, rfl⟩
  have algebraMapIdentity_6 : SubringMatrixCondition_7 μ (o.pr ξ) (isKillingDistinct D.L μ.M)⁻¹ (isKillingDistinct D.L ℂ)⁻¹ := by
    rw [show isKillingDistinct D.L μ.M = (isKillingDistinct D.L ℂ).map (algebraMap ℂ μ.M) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℂ μ.M) _).symm, evalIff_3]
    exact .const r.1 _
  have etaleLam : SubringMatrixCondition_7 μ (o.pr ξ) (of fun i => c.row (w i) (b i))ᵀ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ)))ᵀ := fun i j => ev w b j i
  have e1 := ringHomEqCoeff_2 r.1 (((SubringMatrixCondition_7.const r.1 E₀).mul r.1 algebraMapIdentity_6).mul r.1 etaleLam) Q e
  have e2 := ((ev w₀ b₀).mul r.1 algebraMapIdentity_6).mul r.1 etaleLam
  rw [← hf, (polynomialMvPolynomial_3 f).2, ← mvPolynomialIdentity_43, ← ((lieLeNorm k).1 mk).2 Q hQ, ← mulIdentity_71, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matrixValuationSubring, Matrix.mul_assoc g₀,
    Matrix.mul_assoc g₀] at e1
  have : mulIdentity (monoMvPolynomial g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) (contDiffAtEqFderiv ℂ (m.κ → ℂ)) 1 := ⟨subgroupEquivEval _ _ _⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) s.N 0 := ⟨sh.sz.1.1⟩
  have : submoduleInProof_25 (monoMvPolynomial g ms.1.1) s.L 0 := ⟨sh.sz.1⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) e' 1 := ⟨he⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) T.k 0 := ⟨ms.1.2.2.2.2.1⟩
  have : mulIdentity (monoMvPolynomial g ms.1.1) T.n 0 := ⟨ms.1.2.2.2.1⟩
  have := ForAllDataInProof.intermediateFieldInProof_11.monoMvPolynomial g ms.1.1
  have z := val (s := monoMvPolynomial g ms.1.1) (a := inlEqPow m ξ) r1 (leSupMemUnivLe g 2) (sh.sz.2.2.2.2 Q hQ) (starIdentity ms.1.1) 𝒟 (fun h u => by
    obtain ⟨δ, d, k, mk, t⟩ := i2Impl h (sh.hasFDerivAtIdentity.1 ▸ u)
    exact ⟨δ, d, k, ((lieLeNorm k).1 mk).2 Q hQ, t⟩) gi.1 gi.2.1 (fun j i k => mvPolynomialRec (cs j i k)) (fun i j => by
      obtain ⟨f, h, t⟩ := γ (w₀ i) (b₀ i) (w j) (b j) ((bs i).1.trans (Nat.le_succ 2)) ((hw j).trans (Nat.le_succ 2))
      exact (((polynomialMvPolynomial_3 f).2.symm.trans (congrArg _ (h.trans (ofApplyEqRange c w₀ w b₀ b i j).symm))).trans (e2 i j).2) ▸ mvPolynomialRec t) e
  rw [← e1] at z
  have z1Impl := (en T m _ (up 63) Φ).1 ξ genIdentity ((mvPolynomialMulIdentity g r1 ms p i he q).2 z)
  have z2Impl := ((en T m _ (up 64) Φ).2 (by rw [Sc.succImpl]; exact z1Impl)).2.2.1 _ (subgroupEquivEval _ _ _) dg fx
  exact impMatrix z2Impl (((monoMvPolynomial g ms.1.1).succImpl 64).ge.trans ((monoMvPolynomial g ms.1.1).up (j := 99)))
end PureShimuraBounds.C.IsJacobsonRingMaxSizeTheory
