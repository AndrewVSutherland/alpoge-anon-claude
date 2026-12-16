import P.MixedShimuraVarieties.MixedLieSubalgebras.InfDistCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.MatrixIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C.ExistsNormLeOneLeDivTheory
open Matrix MvPolynomial PureShimura PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition MixedShimura MixedShimura.N MixedShimura.SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt idealMvPowerSeries_2)

section
variable {σ m : Type} {a b : ℕ}
def filterInProof (k : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ w, eval w P = f w
def matrixInProof_40 (k : ℕ) (M : (σ → ℂ) → Matrix m m ℂ) : Prop := ∀ i j, filterInProof k (M · i j)
variable {f f' : (σ → ℂ) → ℂ} {M N : (σ → ℂ) → Matrix m m ℂ}
theorem filterInProof.c (c : ℂ) : filterInProof a fun _ : σ → ℂ => c := ⟨C c, (totalDegree_C c).trans_le a.zero_le, fun _ => eval_C _⟩
theorem filterInProof.x (j : σ) : filterInProof 1 fun w => w j := ⟨MvPolynomial.X j, (totalDegree_X j).le, fun _ => eval_X _⟩
theorem filterInProof.up (h : filterInProof a f) (l : a ≤ b) : filterInProof b f := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem filterInProof.add (h : filterInProof a f) (k : filterInProof a f') : filterInProof a fun w => f w + f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun w => by rw [map_add, e, e']⟩
theorem filterInProof.mul (h : filterInProof a f) (k : filterInProof b f') : filterInProof (a + b) fun w => f w * f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun w => by rw [map_mul, e, e']⟩
theorem filterInProof.mprInProof {ι : Type} [Fintype ι] {g : ι → (σ → ℂ) → ℂ} (h : ∀ i, filterInProof a (g i)) : filterInProof a fun w => ∑ i, g i w := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun w => by simp only [map_sum, e]⟩
theorem filterInProof.natDegreeNeEval [Fintype σ] (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : filterInProof 1 φ := by
  classical
  exact (filterInProof.mprInProof fun j => (filterInProof.x j).mul (filterInProof.c (a := 0) (φ fun k => if j = k then 1 else 0))).imp fun _ u =>
    ⟨u.1, fun w => (u.2 w).trans (φ.pi_apply_eq_sum_univ w).symm⟩
theorem matrixInProof_40.c (A : Matrix m m ℂ) : matrixInProof_40 0 fun _ : σ → ℂ => A := fun _ _ => filterInProof.c _
theorem matrixInProof_40.t (h : matrixInProof_40 a M) : matrixInProof_40 a fun w => (M w)ᵀ := fun i j => h j i
theorem matrixInProof_40.mul [Fintype m] (h : matrixInProof_40 a M) (k : matrixInProof_40 b N) : matrixInProof_40 (a + b) fun w => M w * N w := fun i j => filterInProof.mprInProof fun l => (h i l).mul (k l j)
variable {D : Dt}
theorem matrixGtSub [Fintype σ] (Z : (σ → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ) (z : MatrixMvPolynomialCondition D.n ℂ) : matrixInProof_40 2 fun w => D.e2 (Z w - z) := by
  have h : matrixInProof_40 1 fun w => PureShimura.ad D.L ℂ (Z w - z) := fun i j => ((filterInProof.natDegreeNeEval (entryLinearMap ℂ ℂ i j ∘ₗ SubmoduleCondition_4.matrixInProof_14 D.L ℂ ∘ₗ Z)).add
    (filterInProof.c (PureShimura.ad D.L ℂ (-z) i j))).imp fun _ u => ⟨u.1, fun w => (u.2 w).trans (by beta_reduce; rw [sub_eq_add_neg, SubmoduleCondition_4.addIdentity_2]; rfl)⟩
  simp only [Dt.e2, sq]
  exact fun i j => ((filterInProof.c _).add ((h i j).up one_le_two)).add ((filterInProof.c (a := 0) 2⁻¹).mul (h.mul h i j))
theorem mvPolynomialIff {M : (σ → ℂ) → FlipCondition D.n ℂ} (z : MatrixMvPolynomialCondition D.n ℝ) (h : matrixInProof_40 a M) : ∃ (ι : Type) (Q : ι → MvPolynomial σ ℂ), (∀ l, (Q l).totalDegree ≤ a) ∧
    ∀ w, (∀ l, eval w (Q l) = 0) ↔ D.DifferentiableOnIccCondition (M w) z := by
  choose P p e using ((matrixInProof_40.c (D.pm z)).mul h).mul (matrixInProof_40.c (1 - D.pm z))
  choose P' p' e' using ((matrixInProof_40.c (1 - D.natDegreeNeEval_2 z)).mul h).mul (matrixInProof_40.c (D.natDegreeNeEval_2 z))
  refine ⟨Fin D.n × Fin D.n ⊕ Fin D.n × Fin D.n, Sum.elim (fun q => P q.1 q.2) fun q => P' q.1 q.2,
    Sum.rec (fun q => (p _ _).trans (by omega)) fun q => (p' _ _).trans (by omega), fun w => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, e, e']
  exact and_congr Matrix.ext_iff Matrix.ext_iff
end

theorem rel : MvPolynomialCardCondition := fun g r B μ => by
  have auImpl := PureShimura.L.comapIdentityConnectedComponentIn
  obtain ⟨ι, R, d, hR⟩ := OptimalSubvarieties.hFMembershipIdentity.matrixIdentity_415 (g + r) μ.1 μ.2 (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))
  obtain ⟨n, ν⟩ := isUnitIffEval B.singleIdentity_6
  obtain ⟨τ₀, t₀, -⟩ := B.singleIdentity_6.2.2.2.2.1.2.2 (PureShimura.N.EventuallyNhdsIffBallGermTheory.y0Impl (D := B.DsImpl))
  have y0Impl := PureShimura.N.EventuallyNhdsIffBallGermTheory.y0Impl (D := B.D)
  let T : (toLexInProof B r ⊕ OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ) →ₗ[ℂ] Pt (g + r) :=
    ⟨⟨fun w => of fun i j => w (.inr (.inl (i, j))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := toFunElimBound ℂ B.e ∘ₗ (n ∘ₗ elimInrSumIdentity ∘ₗ T).prod (LinearMap.funLeft ℂ ℂ fun i => Sum.inr (Sum.inr i))
  have p := matrixGtSub Z (elimBound_2 B.e (n τ₀) 0)
  have p' : matrixInProof_40 1 fun w : toLexInProof B r ⊕ OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ => zModMatrix fun e => w (.inl e) := fun i j => filterInProof.x (Sum.inl (Sum.inr (i, j)))
  obtain ⟨ι', Q, q, hQ⟩ := mvPolynomialIff (elimBound_2 B.e (B.π τ₀) B.D.y₀) (((((matrixInProof_40.c (isKillingDistinct B.E.L ℂ)⁻¹).mul p.t).mul (matrixInProof_40.c (isKillingDistinct B.E.L ℂ))).mul p').mul p)
  refine ⟨ι ⊕ ι', Sum.elim (fun l => rename (Sum.map Sum.inl Sum.inl) (R l)) Q, Sum.rec (fun l => (totalDegree_rename_le _ _).trans
    ((d l).trans (by omega))) fun l => (q l).trans (by omega), fun v x m => Sum.forall.trans (and_congr
      (Iff.trans (forall_congr' fun l => ?_) (hR (fun e => v (.inl e)) x.1).1) ((hQ _).trans ?_))⟩
  · rw [Sum.elim_inl, eval_rename]
    exact Eq.congr_left (congrArg (eval · (R l)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have c := ((PureShimura.L.continuousContinuous B.D).1 _ y0Impl).2 _ m.2
  have e : B.E.e2 (Z (Sum.elim v (contDiffAtEqFderiv x)) - elimBound_2 B.e (n τ₀) 0) =
      bkImpl ℂ B.e (B.DsImpl.e2 (n (OptimalSubvarieties.rankLeMinpoly x.1 - τ₀)), B.D.e2 (B.D.co B.D.y₀ x.2)) := by
    rw [← elimBoundIdentity_7 B.prodIdentity_2, map_sub, ← sub_zero (B.D.co _ _), ← elimBoundIdentity_4]
    rfl
  have a := mapMulMkMulMk B.prodIdentity_2 ((auImpl _).1 _ (ν.nil (OptimalSubvarieties.rankLeMinpoly x.1 - τ₀))) ((auImpl _).1 _ (((auImpl _).2.2 _ y0Impl).2.1 _ c.1))
  have t := (((auImpl _).2.2 _ ((elimBoundIff B.prodIdentity_2 _ _).2 ⟨ν.mem _ t₀, y0Impl⟩)).2.2.2 _ _ a (elimBound_8 B.prodIdentity_2 (ν.tr _ t₀ _ m.1.2) c.2.1)).2.2 (zModMatrix v)
  rw [inv_eq_right_inv (PureShimura.N.MatchScalarsInterMemTheory.differentiableAtGtIntegral a), ← e] at t
  exact t.symm

end MixedShimuraBounds.C.ExistsNormLeOneLeDivTheory
