import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.ZariskiClosureBounds.NatEmbeddingCardinal
import P.PureShimuraBounds.SpreadingOutSubrings.RankLeMinpoly
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.C.SupMonoMaxSizeTheory
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory
open GradedRingModels (subgroupInProof AlgebraicNumbersImpl)
open M (inlEqPow modelInProof_2 SubringMatrixCondition_5)
section
variable {s : Sc} {j k n R R' : ℕ} {α β σ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [Fintype σ] {a : α} {u : β} {c c' : ℂ} {z : σ → ℂ}
theorem impAevalIff (h : SubmoduleMatrixCondition ℂ R a u) (l : R ≤ R') : SubmoduleMatrixCondition ℂ R' a u := fun j => (h j).imp fun _ p => ⟨matrixInProof_46 p.1 l, p.2⟩
theorem inrOneNeZero (l : 1 ≤ R) : SubmoduleMatrixCondition ℂ R a (0 : ℂ) := polynomialNotForall (φ := Prod.snd) (fun _ => K.P.addSubmonoidGtA (K := ℂ) (α := α × ℂ) l (Sum.inr ())) rfl ⟨1, one_ne_zero⟩
theorem recInProof_5 {f : σ → β} (h : ∀ i, SubmoduleMatrixCondition ℂ R a (f i)) : SubmoduleMatrixCondition ℂ R a f := fun j => h j.1 j.2
theorem recInProof_6 {γ : Type} [LstSubgroupCondition ℂ γ] {v : γ} (h : SubmoduleMatrixCondition ℂ R a u) (h' : SubmoduleMatrixCondition ℂ R a v) : SubmoduleMatrixCondition ℂ R a (u, v) := fun j => by cases j; exacts [h _, h' _]
theorem exactsInProof_3 [mulIdentity s (Fintype.card σ) 0] (i : σ) (l : 9 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) z (z i) :=
  polynomialNotForall (φ := fun p : (σ → ℂ) × ℂ => p.2 - p.1 i) (natDegreeNeEval_2 s k) (sub_self _) ⟨z i + 1, by simp⟩
variable (r1 : SubringMatrixCondition_5 s.F)
include r1
theorem isAlgClosedIsLocalRing (φ : β → ℂ → ℂ) [h : valuationSubringInProof ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a u) (e : φ u c = 0) (n : ∃ t, φ u t ≠ 0)
    (l : j ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) a c :=
  have b : contDiffAtEqFderiv ℂ α + contDiffAtEqFderiv ℂ β ≤ s.mvPolynomialInProof_3 k := Fintype.card_sum.ge.trans (le_of_add_le_left (Fintype.card_sum.ge.trans (h.up l).c))
  s.succImpl k ▸ r1 α β _ (s.factorialBoundIdentity k) (le_of_add_le_left b) (le_of_add_le_right b) a u c hu (polynomialNotForall (h.up l).h e n)
variable [mulIdentity s (Fintype.card σ) 0] (h : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) z c) (h' : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) z c')
theorem mvPolynomialRec_2 [mulIdentity s n 0] {f g : Fin n → ℂ} (h : ∀ i, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) z (f i)) (h' : ∀ i, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) z (g i)) (l : 9 ≤ k := by omega) :
    SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) z (∑ i, f i * g i) :=
  isAlgClosedIsLocalRing r1 (fun u t => t - ∑ i, u.1 i * u.2 i) (recInProof_6 (recInProof_5 h) (recInProof_5 h')) (sub_self _) ⟨∑ i, f i * g i + 1, by simp⟩
theorem filterUpwardsCastInv [mulIdentity s n 0] (a2 : ∀ x, A 2 x ≤ s.F x) {J Y : FlipCondition n ℂ} (h : ∀ i j, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) z (J i j)) (e : J * Y = 1) (i j)
    (l : 9 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 2)) z (Y i j) :=
  s.succImpl (k + 1) ▸ r1 _ (FlipCondition n ℂ) _ (s.factorialBoundIdentity _) (subgroupEquivEval s _ _) (subgroupEquivEval s _ _) z J _ (impAevalIff (fun p => h p.1 p.2.1 p.2.2) s.up) (impAevalIff (fun _ => ((ForAllDataInProof.intermediateFieldInProof_10
    ((σ → ℂ) × FlipCondition n ℂ) (FlipCondition n ℂ) _ (s.factorialBoundIdentity k) (subgroupEquivEval s _ _) (subgroupEquivEval s _ _) (fun _ p => p.1.2 * p.2 = 1) (aMembership_2 s k) () (z, J) Y e).2 (Set.Subsingleton.countable
      fun _ p _ q => (inv_eq_right_inv p).symm.trans (inv_eq_right_inv q))).1 (i, j, ())) ((a2 _).trans_eq (s.succImpl k).symm))
theorem mvPolynomialSubSelf [mulIdentity s n 0] (n0 : 0 < n) (h : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) z (c ^ n)) (l : 9 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) z c :=
  isAlgClosedIsLocalRing r1 (fun u t => t ^ n - u) h (sub_self _) ((eq_or_ne c 0).elim (fun e => ⟨1, by simp [e, n0.ne']⟩) fun e => ⟨0, by simp [e, n0.ne']⟩)
include h h'
theorem filterUpwardsCastMul (l : 9 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) z (c * c') :=
  isAlgClosedIsLocalRing r1 (fun (u : ℂ × ℂ) t => t - u.1 * u.2) (recInProof_6 h h') (sub_self _) ⟨c * c' + 1, by simp⟩
theorem mvPolynomialEqOrNe (l : 9 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) z (c / c') := by
  rcases eq_or_ne c' 0 with rfl | e
  · rw [div_zero]; exact inrOneNeZero (K.P.starIdentity (s.factorialBoundIdentity _))
  exact isAlgClosedIsLocalRing r1 (fun (u : ℂ × ℂ) t => t * u.2 - u.1) (recInProof_6 h h') (by simp [e]) ⟨(c + 1) / c', by simp [e]⟩
end
theorem rowIdentity_2 {D : Dt} {K : GaloisActionOnPoints.HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n : ℕ} (c c' : IntegralLieConnections.LstSubgroupCondition μ n) {B : Type} [CommRing B] (ψ : B →+* μ.M) (d : Fin n → B → B)
    (hd : ∀ i f, ψ (d i f) = c.δ i (ψ f)) {J Y : FlipCondition n B} (hJImpl : ∀ b i, ψ (J b i) = c.δ i (c'.t b)) (hY : ∀ i j, ψ (Y i j) = c'.δ j (c.t i))
    (Q : ℕ → B → Prop) (q0 : ∀ k, Q k 0) (q1Impl : ∀ b i, Q 0 (J b i))
    (q2Impl : ∀ k f, Q k f → Q (k + 1) f ∧ ∀ j, Q (k + 1) (∑ i, Y i j * d i f) ∧ ∀ i, Q (k + 1) (Y i j * f)) (l : ℕ) (u : Fin l → Option (Fin n)) (b) :
    ∃ κ : (Fin l → Option (Fin n)) × Fin n → B, (∀ v, Q l (κ v)) ∧
      c'.row (List.ofFn u).reduceOption b = ∑ v, ψ (κ v) • c.row (List.ofFn v.1).reduceOption v.2 := by
  induction l with
  | zero => exact ⟨fun v => J b v.2, fun _ => q1Impl _ _, by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp only [List.ofFn_zero, hJImpl]; exact addEqSum_6 b⟩
  | succ l ih =>
    obtain ⟨κ, a, e⟩ := ih fun i => u i.succ
    have S : ∀ G : (Fin (l + 1) → Option (Fin n)) × Fin n → MatrixMvPolynomialCondition D.n μ.M, ∑ v, G v =
        ∑ v : (Fin l → Option (Fin n)) × Fin n, (G (Fin.cons none v.1, v.2) + ∑ i, G (Fin.cons (some i) v.1, v.2)) := fun G => by
      rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Option (Fin n)).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Fintype.sum_option _)
    rw [List.ofFn_succ]
    cases u 0 with
    | none => exact ⟨fun v => (v.1 0).elim (κ (Fin.tail v.1, v.2)) fun _ => 0, fun v => by
        beta_reduce; cases v.1 0; exacts [(q2Impl _ _ (a _)).1, q0 _], by rw [S]; simpa [List.ofFn_succ] using e⟩
    | some j =>
      refine ⟨fun v => (v.1 0).elim (∑ i, Y i j * d i (κ (Fin.tail v.1, v.2))) fun i => Y i j * κ (Fin.tail v.1, v.2), fun v => by
        beta_reduce; cases v.1 0; exacts [((q2Impl _ _ (a _)).2 j).1, ((q2Impl _ _ (a _)).2 j).2 _], funext fun p => ?_⟩
      rw [S, List.reduceOption_cons_of_some, show c'.row (j :: _) b p = c'.δ j (c'.row _ b p) from rfl, sumIdentity_47 c c', e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Derivation.leibniz, Finset.mul_sum,
        Finset.sum_mul, Fin.cons_zero, Fin.tail_cons, Option.elim, List.ofFn_succ, Fin.cons_succ, List.reduceOption_cons_of_none,
        List.reduceOption_cons_of_some, hd, hY, ← Finset.sum_add_distrib]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_)
      change _ = _ + _ * c.δ i (c.row _ _ p)
      ring
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R R' : ℕ} {ξ x : T.X} {ε : T.F →+* ℂ}
theorem modelInProof_7 (h : modelInProof_2 m R) (l : R ≤ R') : modelInProof_2 m R' :=
  ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.eqvAddSubmonoid h.2.2.2.2.2 l⟩
theorem impImpLeft {f} (h : M.SubringMonoCondition m R f) (l : R ≤ R') : M.SubringMonoCondition m R' f :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).imp fun _ p => ⟨matrixInProof_46 p.1 l, p.2⟩, k.2.2.2⟩
theorem existsIsFractionRingLiftAlgebraMap (h : subgroupInProof_4 ξ ε) : ∃ e : T.Ω →+* ℂ, (∀ f, e (T.ι f) = T.ev ξ f) ∧ ∀ f, e (T.φ f) = ε f :=
  have k := IsFractionRing.lift_algebraMap (K := T.Ω) (g := (T.ev ξ).toRingHom) h.1
  ⟨_, k, fun f => let ⟨_, A, _, B, _, _, _, n, e1, e2⟩ := h.2 f
    mul_right_cancel₀ n (((congrArg _ (k B).symm).trans ((map_mul _ _ _).symm.trans ((congrArg _ e1).trans (k A)))).trans e2.symm)⟩
theorem lead {e : T.Ω →+* ℂ} (he : ∀ f, e (T.ι f) = T.ev ξ f) {ω : T.Ω} (h : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (e ω)) :
    ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, matrixInProof_9 R P ∧ aeval m.z P ≠ 0 ∧ ∃ u, ω * T.ι (aeval m.z P) = T.ι u := by
  obtain ⟨P, hP, e0, t, n⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbersImpl ℂ) (x := P)).2 fun c h => (mem_coeffs_iff.1 h).elim fun α k =>
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((hP.2 α).imp fun _ p => ⟨p.1, p.2.2.2⟩))⟩, k.2.symm⟩
  obtain ⟨p, -, p2, p3Impl⟩ := K.R.opt P
  have aevalEqOptionEquivLeft : ∀ t, (p.map (aeval m.z).toRingHom).eval₂ (e.comp T.ι) t = ev (inlEqPow m ξ, t) (map (algebraMap AlgebraicNumbersImpl ℂ) P) := fun t => by
    rw [Polynomial.eval₂_map, show (e.comp T.ι).comp (aeval m.z).toRingHom = (aeval (inlEqPow m ξ) : MvPolynomial m.κ AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] ℂ).toRingHom from
      RingHom.ext fun G => (he _).trans (comp_aeval_apply _ _ G)]
    exact (p3Impl ℂ _ t).trans <| Eq.trans (congrArg (aeval · P) (funext fun j => by cases j <;> rfl)) (eval_map _ _ _).symm
  generalize hq : p.map (aeval m.z).toRingHom = q at aevalEqOptionEquivLeft
  have k : aeval m.z (p.coeff q.natDegree) = q.leadingCoeff :=
    (Polynomial.coeff_map (aeval m.z).toRingHom _).symm.trans (congrArg (Polynomial.coeff · q.natDegree) hq)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q ω ((map_eq_zero e).1
    ((Polynomial.hom_eval₂ _ _ _ _).trans ((aevalEqOptionEquivLeft _).trans e0))))
  exact ⟨_, ⟨(p2 _).1.trans ((Finset.sup_mono (support_map_of_injective P (algebraMap AlgebraicNumbersImpl ℂ).injective).ge).trans hP.1), fun α =>
    ((p2 _).2 α).elim fun α' e => e ▸ K.P.memLiftsLiftsIffCoeffLifts (algebraMap AlgebraicNumbersImpl ℂ) (coeff_map (algebraMap AlgebraicNumbersImpl ℂ) P α' ▸ hP.2 α')⟩, k.trans_ne
      (Polynomial.leadingCoeff_ne_zero.2 fun z => n (by rw [← aevalEqOptionEquivLeft, z, Polynomial.eval₂_zero])), u, by rw [k, hu, Algebra.smul_def, mul_comm]⟩

end PureShimuraBounds.C.SupMonoMaxSizeTheory
