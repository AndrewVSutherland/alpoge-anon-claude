import P.PureShimuraBounds.SpreadingOutSubrings.OnGoalSubmatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.J
open Matrix PureShimura PureShimura.IntegralLieConnections
open K (mulIdentity sAImpl monoMvPolynomial subgroupEquivEval)
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is AlgebraicNumbersImpl)
open matrixInProof_3 (idealEqFinrank)
open M (inlEqPow modelInProof_2 GeneralPositionImpl submoduleAddSubmonoid SubringMonoCondition)
variable {F : ℕ → ℕ} (H : filterInProof_5 F) {T : subgroupInProof} {D : Dt} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {K : GaloisActionOnPoints.HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {ψ : T.F →+* μ.M} (prodEqZero : FrameCastCondition μ o m ψ)
  {n N R : ℕ} {a : subalgebraInProof_5 m n} {c : IntegralLieConnections.LstSubgroupCondition μ n} (hc : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) {x ξ : T.X} {ε : T.F →+* ℂ}
  {g : T.G} {π : T.F →+* T.F} {π' : μ.M ≃ₐ[ℂ] μ.M} (pl : μ.SubalgebraAbsoluteValueCondition (o.mat g) π') (matInProof_15 : ∀ f, ψ (π f) = π' (ψ f))
  {κ : submoduleInProof_6 n → submoduleInProof_6 n → T.F} {j : Matrix (submoduleInProof_6 n) (Fin N) T.F} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} {I : toLexInProof (submoduleInProof_6 n) n N}
variable (I w b) in
def matrixSubmodule_2 : Prop := (I.casesZero = fun i u u' => derivMemW u' = i :: derivMemW u ∧ u'.2 = u.2) ∧ (I.z = fun b => (fun _ => none, b)) ∧
  ∀ k, derivMemW (I.β k) = w k ∧ (I.β k).2 = b k
theorem existsMatrixSubmodule_3 (h : ∀ i, (w i).length ≤ 2) (b : Fin N → Fin n) : ∃ I, matrixSubmodule_2 w b I := by
  choose β h1 h2 using fun k => submoduleIdentity_139 (w k) (Nat.le_succ_of_le (h k)) (b k)
  choose finiteIndexInProof_6 h3 h4 using fun l k => submoduleIdentity_139 (l :: w k) (Nat.succ_le_succ (h k)) (b k)
  exact ⟨⟨_, _, β, finiteIndexInProof_6, fun l k => show derivMemW (finiteIndexInProof_6 l k) = l :: derivMemW (β k) ∧ (finiteIndexInProof_6 l k).2 = (β k).2 by rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩⟩,
    rfl, rfl, fun k => ⟨h1 k, h2 k⟩⟩
include hc matInProof_15 in
theorem contDiffAtEqFderiv_2 {Γ e} : rowInProof I (fun o => (j.map (iSqEval π a.d o)).map ψ) (ψ ∘ cardBound_4 a.d κ (π ∘ a.t)) Γ e ↔
    rowInProof I (fun o => (j.map ψ).map (iSqEval π'.toRingHom (fun i => (c.δ i).restrictScalars ℤ) o))
      (cardBound_4 (fun i => (c.δ i).restrictScalars ℤ) ((of κ).map ψ) fun b => π' (c.t b)) Γ e := by
  refine iff_of_eq (congrArg₂ (rowInProof I · · Γ e) (funext fun o => Matrix.ext fun u i => ?_) (funext fun i => ?_))
  · rcases o with (_ | _) | l
    exacts [rfl, matInProof_15 _, (hc l).2 _]
  · rcases i with ⟨_ | l, u, v⟩ | ⟨p, l⟩
    exacts [rfl, (hc l).2 _, ((hc l).2 _).trans (congrArg (c.δ l) ((matInProof_15 _).trans (congrArg π' (hc p).1)))]
include hc pl matInProof_15 in
theorem cardBoundGt (wi : matrixSubmodule_2 w b I) {V : Matrix (Fin N) (Fin D.n) μ.M} {W : Matrix (Fin D.n) (Fin N) μ.M}
    (fIff : j.map ψ * V = of fun u => c.row (derivMemW u) u.2) (valuationLePow_2 : V * W = 1) (hκ : ∀ u, (π' ∘ c.row (derivMemW u) u.2) ᵥ*
      (idealEqFinrank (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (derivMemW v) v.2) :
    ∃ Γ e, rowInProof I (fun o => (j.map (iSqEval π a.d o)).map ψ) (ψ ∘ cardBound_4 a.d κ (π ∘ a.t)) Γ e := by
  have k : ∀ u, (π' ∘ c.row (derivMemW u) u.2) ᵥ* (idealEqFinrank (o.mat g)).map (algebraMap ℂ μ.M) =
      ((of κ).map ψ * of fun u : submoduleInProof_6 n => c.row (derivMemW u) u.2) u := fun u =>
    (hκ u).trans (vecMul_eq_sum ((of κ).map ψ u) (of fun u : submoduleInProof_6 n => c.row (derivMemW u) u.2)).symm
  have kroneckerMapEqTrace := fun u => (k u).symm.trans (P.pullEqRow c (P.isUnitMat g) pl (derivMemW u) u.2).symm
  simp only [contDiffAtEqFderiv_2 hc matInProof_15]
  refine traceIdentity_5 (g := (idealEqFinrank (o.mat g)).map (algebraMap ℂ μ.M)) fIff valuationLePow_2 (fun i u u' h => ?_) (funext k) (fun p => ?_) fun i r => ?_
  · rw [wi.1] at h
    change c.δ i ∘ c.row (derivMemW u) u.2 = c.row (derivMemW u') u'.2
    rw [h.1, h.2]
    rfl
  · rw [kroneckerMapEqTrace, wi.2.1]
    exact P.addEqSum_6 (c := c) (c' := P.pull c (P.isUnitMat g) pl) p
  · refine (congrArg (c.δ i ∘ ·) (kroneckerMapEqTrace (I.β r))).trans ((P.sumIdentity_398 (c := P.pull c (P.isUnitMat g) pl) (c' := c) i _).trans
      (Finset.sum_congr rfl fun l _ => ?_))
    have h := I.h l r
    rw [wi.1] at h
    rw [kroneckerMapEqTrace, h.1, h.2]
    rfl
include prodEqZero hc pl matInProof_15 in
theorem evalEqZero_21 (zModIdentity_9 : GenNeBotCondition) (wi : matrixSubmodule_2 w b I) (iso : D.subsemiringDep D (o.mat g)) (finrankEqProd : subringInProof_13 D (o.mat g) (o.pr x)) (coeffIffRange : c.CoeffEvalCondition (o.pr x)) (hx : a.subalgebraInProof x)
    (lieLeNorm : ∀ f z, Val m.Γ x f z → SubMembershipSubmoduleCondition_2 (ψ f)) (valInProof_35 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) {v : Matrix (submoduleInProof_6 n) (Fin N) ℂ}
    (hvImpl : ∀ u i, Val m.Γ x (j u i) (v u i)) (comapIffValuation : Cc I v) (q : Qq I (fun o => (j.map (iSqEval π a.d o)).map ε, ε ∘ cardBound_4 a.d κ (π ∘ a.t))) :
    ∃ Z : FlipCondition N T.F, Z * j.submatrix I.β id = 1 ∧ ((j * Z).map ψ * of fun i => c.row (w i) (b i)) = of fun u => c.row (derivMemW u) u.2 := by
  have hValuationLtOne_5 : ∀ f z, Val ⊥ x f z → Val ⊥ x (π f) z := fun f z h => by
    rw [prodEqZero.val] at h ⊢
    have k := (pl (ψ f)).2 _ coeffIffRange.1
    rw [finrankEqProd.1] at k
    rw [matInProof_15]
    exact ⟨k.1.2 h.1, (k.2 (k.1.2 h.1)).trans h.2⟩
  have hValIdentity : ∀ i f, (∃ z, Val ⊥ x f z) → ∃ z, Val ⊥ x (a.d i f) z := fun i f ⟨z, h⟩ =>
    ⟨_, (prodEqZero.val _ _ _).2 ⟨(hc i).2 f ▸ (coeffIffRange.2 i).2 _ ((prodEqZero.val _ _ _).1 h).1, rfl⟩⟩
  choose natDegreeBound hd using fun i u k => existsVal_3 m a x hx i _ _ (hvImpl u k)
  choose k' hk using show ∀ i, ∃ z, Val ⊥ x (cardBound_4 a.d κ (π ∘ a.t) i) z by
    rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
    exacts [valInProof_35 u v, hValIdentity l _ (valInProof_35 u v), hValIdentity l _ ⟨_, hValuationLtOne_5 _ _ (P.valInProof_2 (valCast a hx p))⟩]
  obtain ⟨-, Γ, e, Z, E, z⟩ := algebraMapIdentity_4 (I := I) ε (w := fun o => j.map (iSqEval π a.d o)) (w' := Sum.elim (fun _ => v) fun i => of (natDegreeBound i)) (by
    rintro ((_ | _) | l) u i
    exacts [P.valInProof_2 (hvImpl u i), hValuationLtOne_5 _ _ (P.valInProof_2 (hvImpl u i)), P.valInProof_2 (hd l u i)]) hk (fun _ => comapIffValuation.1) q
  have E' := (contDiffAtEqFderiv_2 hc matInProof_15).1 (E.map ψ)
  have finsuppAntidiagIffDegree : ∀ f : subringInProof_95 T ⊥ x, ψ f ∈ μ.O (o.pr x) := fun f => ((prodEqZero.val _ _ _).1 (valSubring f)).1
  have z' : (Z.map (↑)).map ψ * (j.map ψ).submatrix I.β id = 1 :=
    (Matrix.map_mul (f := ψ)).symm.trans ((congrArg (·.map ψ) z).trans (Matrix.map_one _ ψ.map_zero ψ.map_one))
  let Q : RangeIsAlgClosedCondition μ.M N n := ⟨c.t, fun i => (c.δ i).restrictScalars ℤ, 0, 0, fun i => ((Γ i).map (↑)).map ψ, (j.map ψ).submatrix I.z id, 0⟩
  have jt := matrixNeZero Q (j := j.map ψ) (fun p => congrArg (j.map ψ) (congrFun wi.2.1 p)) fun i u u' h => E'.1 i u u' (wi.1 ▸ h)
  have finValuation : (of fun i => Q.supportMemIdeal (w i) (b i)) = (j.map ψ).submatrix I.β id :=
    funext fun i => (congrArg₂ Q.supportMemIdeal (wi.2.2 i).1 (wi.2.2 i).2).symm.trans (jt _)
  obtain ⟨X, hX⟩ := comapIffValuation.2
  refine ⟨Z.map (↑), z, funext fun u => ?_⟩
  have U := zModIdentity_9 D K μ n c N _ π' _ Q ((e.map (↑)).map ψ) ((Z.map (↑)).map ψ) w b iso finrankEqProd pl coeffIffRange
    (fun i => ⟨rfl, (hc i).1 ▸ lieLeNorm _ _ (valCast a hx i), fun _ => rfl⟩)
    (fun i p => ⟨⟨((prodEqZero.val _ _ _).1 (P.valInProof_2 (hvImpl _ _))).1, lieLeNorm _ _ (hvImpl _ _)⟩, fun k => ⟨finsuppAntidiagIffDegree _, fun γ h σ s => ?_, finsuppAntidiagIffDegree _, finsuppAntidiagIffDegree _,
      fun γ h σ s => ?_⟩⟩)
    (by rw [finValuation]; exact z')
    (P.rankEqN ((congrArg (· * X) (Matrix.ext fun p k => ((prodEqZero.val _ _ _).1 (P.valInProof_2 (hvImpl (I.z p) k))).2)).trans hX))
    (flat E' z' fun i f => (P.sumIdentity_47 (P.pull c (P.isUnitMat g) pl) c i _).trans
      (Finset.sum_congr rfl fun l _ => congrArg _ (P.derivationIdentity_11 _ _)))
    ((congrArg (submatrix · I.z id) E'.2.1).trans E'.2.2.1) (derivMemW u) u.2
  · rw [jt] at U
    rw [Matrix.map_mul]
    exact U.symm
  · refine congrFun₂ (existsExpSym_5 σ.toRingHom z' (Matrix.ext fun _ _ => lieLeNorm _ _ (hvImpl _ _) γ h σ s) ?_) p k
    rw [show (j.map ψ).submatrix I.β id * Q.Γ i = _ from (E.map ψ).gam i]
    exact Matrix.ext fun _ _ => (map_sub σ _ _).trans (congrArg₂ _ (lieLeNorm _ _ (hvImpl _ _) γ h σ s) (lieLeNorm _ _ (hd _ _ _) γ h σ s))
  · refine congrFun₂ (existsExpSym_5 σ.toRingHom z' (Matrix.ext fun _ _ => lieLeNorm _ _ (hvImpl _ _) γ h σ s) ?_) p k
    rw [mul_eq_one_comm.1 z']
    exact Matrix.map_one _ (map_zero _) (map_one _)

include H prodEqZero hc pl matInProof_15 in
theorem small (zModIdentity_9 : GenNeBotCondition) (h0 : modelInProof_2 m R) (lamIdentity : N ≤ R) (gp : subgroupInProof_4 ξ ε) (iso : D.subsemiringDep D (o.mat g)) (finrankEqProd : subringInProof_13 D (o.mat g) (o.pr x))
    (coeffIffRange : c.CoeffEvalCondition (o.pr x)) (hx : a.subalgebraInProof x) (lieLeNorm : ∀ f z, Val m.Γ x f z → SubMembershipSubmoduleCondition_2 (ψ f)) (pb : PbImpl g π)
    (idealSpan : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) {p : (m.κ → ℂ) → ℂ} (hp : addSubmonoidInProof ℂ R p) (isPrimeInProof_24 : ∀ x, T.ev x (m.J a.I) = p (inlEqPow m x))
    (mvPolynomialBound_2 : MvPolynomialMatrixCondition ℂ R (inlEqPow m x)) (r1 : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (inlEqPow m ξ)) (r2 : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (inlEqPow m (g • ξ)))
    {Q : RangeIsAlgClosedCondition (subringInProof_95 T m.Γ x) N n} (ok : Q.SubringLamCondition) (re : IntegralLieConnections.Real c Q (ψ.comp (subringInProof_95 T m.Γ x).subtype) (of fun i => c.row (w i) (b i)))
    (hw : ∀ i, (w i).length ≤ 2 ∧ Q.supportMemIdeal (w i) (b i) = Pi.single i 1) {Y : FlipCondition N (subringInProof_95 T m.Γ x)}
    (kl : (of fun i => c.row (w i) (b i)) * (isKillingDistinct D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ *
      Y.map (ψ.comp (subringInProof_95 T m.Γ x).subtype) = 1)
    (hj : ∀ u k, ψ (j u k) = cardEqT c (derivMemW u) u.2 (w k) (b k) ∧ subringMvPolynomial_3 R m a (fun _ => True) (j u k))
    (complexInProof_30 : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) fun u v => ε (κ u v)) (valInProof_35 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) (hκ : ∀ u, (π' ∘ c.row (derivMemW u) u.2) ᵥ*
      (idealEqFinrank (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (derivMemW v) v.2) :
    SubmoduleMatrixCondition ℂ ((monoMvPolynomial H.g h0.1).mvPolynomialInProof_3 28) (inlEqPow m ξ) (of fun (u : submoduleInProof_6 n) k => ε (Q.supportMemIdeal (derivMemW u) u.2 k)) := by
  obtain ⟨I, wi⟩ := existsMatrixSubmodule_3 (fun i => (hw i).1) b
  have u0 := fun i => (monoMvPolynomial H.g h0.1).up (Nat.zero_le i)
  have := fun i => H.coeffEqSign.sAImpl ((monoMvPolynomial H.g h0.1).factorialBoundIdentity i)
  have := algebraMapNeZero H h0.1 h0.2.1
  have := algebraMapNeZero H h0.1 (a.hn.trans_le h0.2.2.2.1)
  have := algebraMapNeZero H h0.1 lamIdentity
  have instIsUltrametricDistMatrix := fun i => matrixEqN H h0.1 (Fintype.card (submoduleInProof_6 n)) i
  have hSubalgebraEqOneSmul : a.subalgebraInProof ξ := one_smul T.G ξ ▸ subalgebraInProof_70 a gp.1 hx 1
  obtain ⟨r, hr⟩ : ∃ r, r = of fun u : submoduleInProof_6 n => Q.supportMemIdeal (derivMemW u) u.2 := ⟨_, rfl⟩
  have e1 : r.map (ψ.comp (subringInProof_95 T m.Γ x).subtype) * (of fun i => c.row (w i) (b i)) = of fun u => c.row (derivMemW u) u.2 :=
    hr ▸ funext fun u => P.rowIdentity_3 re _ _
  have e2 : j.map ψ = (of fun u : submoduleInProof_6 n => c.row (derivMemW u) u.2) * ((isKillingDistinct D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) :=
    Matrix.ext fun u k => (hj u k).1
  have tr := fun V W => cardBoundGt (j := j) (V := V) (W := W) (κ := κ) hc pl matInProof_15 wi
  have logMax_2 := fun j v => evalEqZero_21 (j := j) (v := v) (ε := ε) prodEqZero hc pl matInProof_15 zModIdentity_9 wi iso finrankEqProd coeffIffRange hx lieLeNorm valInProof_35
  generalize (of fun i => c.row (w i) (b i)) = 𝓔 at *
  have e3Impl : j.map ψ * Y.map (ψ.comp (subringInProof_95 T m.Γ x).subtype) = r.map (ψ.comp (subringInProof_95 T m.Γ x).subtype) := by
    rw [e2, ← e1, Matrix.mul_assoc _ 𝓔, Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, kl, Matrix.mul_one]
  have e4 : j * Y.map (↑) = r.map (↑) := Matrix.map_injective ψ.injective ((Matrix.map_mul (f := ψ)).trans e3Impl)
  replace tr := tr (Y.map (ψ.comp (subringInProof_95 T m.Γ x).subtype) * 𝓔) ((isKillingDistinct D.L μ.M)⁻¹ * 𝓔ᵀ) (by rw [← Matrix.mul_assoc, e3Impl, e1])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, mul_eq_one_comm.1 kl]) hκ
  have hC : ∀ v : Matrix (submoduleInProof_6 n) (Fin N) ℂ, (∀ u i, Val ⊥ x (j u i) (v u i)) → Cc I v := fun v hvImpl => by
    have := (subringInProof_164 T m.Γ x).charZero
    obtain ⟨X, hX⟩ := uEqToLex ok
    have e : v * Y.map (subringInProof_164 T m.Γ x) = r.map (subringInProof_164 T m.Γ x) := Matrix.ext fun u k => cIdentity_3
      (algebraMapEqSum _ fun i => valInProof_10 (hvImpl u i) (P.valInProof_2 (valSubring (Y i k))))
      ((congrArg (Val ⊥ x · _) (congrFun₂ e4 u k)).mpr (P.valInProof_2 (valSubring (r u k))))
    have one := Matrix.map_one (n := Fin N) _ (subringInProof_164 T m.Γ x).map_zero (subringInProof_164 T m.Γ x).map_one
    have rβ : r.submatrix I.β id = 1 := funext fun k => by
      rw [hr]
      change Q.supportMemIdeal (derivMemW (I.β k)) (I.β k).2 = _
      rw [(wi.2.2 k).1, (wi.2.2 k).2, (hw k).2]
      exact funext fun l => (Pi.single_apply k 1 l).trans (if_congr eq_comm rfl rfl)
    have algebraMapEqSingle : r.submatrix I.z id = Q.l := by rw [hr, wi.2.1]; rfl
    refine ⟨(isUnit_det_of_right_inverse ((congrArg (submatrix · I.β id) e).trans
      ((congrArg (·.map (subringInProof_164 T m.Γ x)) rβ).trans one))).ne_zero, Y.map (subringInProof_164 T m.Γ x) * X.map (subringInProof_164 T m.Γ x), ?_⟩
    rw [← Matrix.mul_assoc, show v.submatrix I.z id * Y.map (subringInProof_164 T m.Γ x) = Q.l.map (subringInProof_164 T m.Γ x) from (congrArg (submatrix · I.z id) e).trans
      (congrArg (·.map (subringInProof_164 T m.Γ x)) algebraMapEqSingle), ← Matrix.map_mul, hX]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have rtImpl := isAlgClosedIsLocalRing H h0.1 0 (submoduleIntermediateField_2 _ (fun b : Fin n => a.I (b.cast a.hn).succ) (a.I 0)) (rBound_26 h0.2.1) r2
  rw [← funext fun b => cIdentity_3 (gp.2 _) ((idealSpan _ _ _).2 (P.valInProof_2 (valCast a (subalgebraInProof_70 a gp.1 hx g) b)))] at rtImpl
  have fractionRingAlgebraMap := fun i => H.fractionRingAlgebraMap T m _ (modelInProof_7 h0 (u0 i)) ξ ε gp n a
  obtain ⟨j', ⟨v, hvImpl, comapIffValuation⟩, q, rj⟩ := spec H a (modelInProof_7 h0 (u0 6)) gp hx pb idealSpan (fun j => (hp j).imp fun _ h => ⟨AckLeAckLtAckRightTheory.matrixInProof_46 h.1 (u0 _), h.2⟩)
    isPrimeInProof_24 (fun j => AckLeAckLtAckRightTheory.subringMono (mvPolynomialBound_2 j) (u0 _)) (impAevalIff r1 (u0 _)) (impAevalIff r2 (u0 _)) (instIsUltrametricDistMatrix 5).le ((Fintype.card_fin N).trans_le (lamIdentity.trans (u0 _)))
    (matrixEqN H h0.1 (Fintype.card (elimAddCases (submoduleInProof_6 n) n)) 5).le (fun u k => (hj u k).2.imp fun _ h => ⟨h.1.trans (u0 _), h.2⟩)
    (k := cardBound_4 a.d κ (π ∘ a.t)) (recInProof_5.2 (by
      rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
      exacts [impAevalIff (recInProof_5.1 (recInProof_5.1 complexInProof_30 u) v) (u0 _), impAevalIff (fractionRingAlgebraMap 5 l _ hSubalgebraEqOneSmul (impAevalIff (recInProof_5.1 (recInProof_5.1 complexInProof_30 u) v) (u0 _)))
        ((monoMvPolynomial H.g h0.1).succImpl 5).ge, impAevalIff (fractionRingAlgebraMap 5 l _ hSubalgebraEqOneSmul (recInProof_5.1 rtImpl p)) ((monoMvPolynomial H.g h0.1).succImpl 5).ge]))
    (PureShimuraBounds.K.P.eqvAddSubmonoid (mvPolynomialInProof_529 (sAImpl ((monoMvPolynomial H.g h0.1).factorialBoundIdentity (1 + 1))) I) (relIntermediateField H h0.1 2 30))
    (PureShimuraBounds.K.P.eqvAddSubmonoid (mvPolynomialInProof_481 (sAImpl ((monoMvPolynomial H.g h0.1).factorialBoundIdentity (1 + 1))) I) (relIntermediateField H h0.1 2 36)) hC
    fun x' w' k' h1 h2 d => (algebraMapIdentity_4 ψ (w := fun o => j.map (iSqEval π a.d o)) h1 h2 d fun _ => tr).1
  obtain ⟨Z, z, e5⟩ := logMax_2 j' v hvImpl comapIffValuation q
  have e6 : j' * Z = r.map (↑) := Matrix.map_injective ψ.injective (by
    have := congrArg (· * (isKillingDistinct D.L μ.M)⁻¹ * 𝓔ᵀ * Y.map (ψ.comp (subringInProof_95 T m.Γ x).subtype)) (e5.trans e1.symm)
    simp only [Matrix.mul_assoc] at this kl
    rwa [kl, Matrix.mul_one, Matrix.mul_one] at this)
  have := isAlgClosedIsLocalRing H h0.1 (22 + 1) (submoduleGtSubmatrix _ I) (rBound_26 h0.2.1) (impAevalIff rj (Function.iterate_add_apply F 17 6 R).ge)
  rw [inv_eq_left_inv (A := (j'.map ε).submatrix I.β id) (B := Z.map ε) ((Matrix.map_mul (f := ε)).symm.trans
    ((congrArg (·.map ε) z).trans (Matrix.map_one _ ε.map_zero ε.map_one))), ← Matrix.map_mul, e6, hr] at this
  exact this
end PureShimuraBounds.C.J
