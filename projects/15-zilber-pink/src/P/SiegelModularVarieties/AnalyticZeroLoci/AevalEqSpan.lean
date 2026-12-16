import P.SiegelModularVarieties.AnalyticZeroLoci.YUConditionMatrixConditionCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.AtPrimeOptionEquivLeft
import P.PureShimuraBounds.ZariskiClosureBounds.Range

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.OptMemAlgebraicClosureIffTheory
open MvPolynomial PureShimura.Z PureShimuraBounds.AckLeAckLtAckRightTheory
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10 Indep)

variable {σ τ κ : Type} {η y : κ → ℂ} {S : Subring (ℂ × ℂ)} {D D' : ℕ} {B B' : ℝ} {f : MvPolynomial σ ℤ}
theorem eisensteinSeriesUpperHalfPlane (g : SubringMvPolynomialCondition AlgebraicNumbersImpl S) (h : ∀ j, (η j, y j) ∈ S) : y ∈ Yv η := fun _ u =>
  Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) y)).2 (fun P v => g.1 _ (v.2.subst (motive := fun a => (a, _) ∈ S)
    (grImpl (RingHom.id ℂ) h P fun m => g.2 _ (v.1 m)))) u
theorem existsIsUnitFactorial {η y : σ → ℂ} (h : ∀ j, (η j, y j) ∈ S) (P : MvPolynomial σ ℤ) : (aeval η P, aeval y P) ∈ S :=
  grImpl (algebraMap ℤ ℂ) h P fun m => intCast_mem S (P.coeff m)
theorem submoduleInProof_220 (h : submoduleInProof_10 f D B) (d : D ≤ D') (b : B ≤ B') (p : 0 ≤ B') : submoduleInProof_10 f D' B' := fun t ρ r u =>
  (h t ρ r u).trans (mul_le_mul b (pow_le_pow_right₀ r d) (by positivity) p)
theorem matrixRename (h : submoduleInProof_10 f D B) (e : σ → τ) : submoduleInProof_10 (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem derivIdealSheafIteratePowLeAddAddLe (n : ℕ) : SiegelOptimalBounds.iteratedTower 3 n ≤ A 1 n := by
  have p : ∀ a b, a ≤ b → 2 ^ a ≤ finrankEqSubmodule b := fun a b h => derivIdealSheafIterate_pow_le (by omega) (by omega)
  have := add_add_one_le_ack (4 + 1) n
  exact (p _ _ (p _ _ (p n n le_rfl))).trans ((powLeAck_4 3 n).trans (((ack_mono_right 4 (by omega)).trans (ack_succ_succ 4 n).ge).trans
    (ack_succ_right_le_ack_succ_left 5 n)))

theorem derivationEqTop (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (dep : MixedSiegelBounds.H.TotalDegreeIdealCondition) : AlgebraicNumbersIsAlgebraicCondition := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := dep κ ℂ x ∅ ∅ f R g subset_rfl fun n => (derivIdealSheafIteratePowLeAddAddLe n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (auImpl AlgebraicNumbersImpl ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have totalDegreeGt : ∀ j, x j ∈ AlgebraicNumbersImpl := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen AlgebraicNumbersImpl (ht.comp e e.injective) fun i => ⟨x i, totalDegreeGt i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => existsIsUnitFactorial (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (totalDegreeGt j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (totalDegreeGt j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (totalDegreeGt j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : SiegelOptimalBounds.iteratedTower 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (derivIdealSheafIteratePowLeAddAddLe _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ AlgebraicNumbersImpl).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), submoduleInProof_220 (matrixRename (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, eisensteinSeriesUpperHalfPlane G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (matrixRename u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

theorem aevalEqSpan (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (p2 : SiegelModularVarieties.IntegralClosureBounds.BinaryPolynomialImpl) : ProofCondition := by
  rintro s κ _ η _ R g n ⟨algebraicIndependentElim, eq⟩ ι _ π I rfl x hx ind
  obtain ⟨S, G, h, H⟩ := spec AlgebraicNumbersImpl (ξ := η ∘ π) (x := x) fun P u => (aeval_map_algebraMap ℂ x P).symm.trans (hx _ (Ideal.subset_span
    ⟨fun m => coeff_map (algebraMap AlgebraicNumbersImpl ℂ) P m ▸ (P.coeff m).2, (aeval_map_algebraMap ℂ _ P).trans u⟩))
  have c : Fintype.card (Fin s) ≤ R := (Fintype.card_le_of_injective _ algebraicIndependentElim.injective.of_comp).trans n
  let ψ : MvPolynomial (Fin s) ℤ →+* MvPolynomial ι AlgebraicNumbersImpl := eval₂Hom (Int.castRingHom _) (X ∘ I)
  suffices k : ∀ j, ∃ y, (η j, y) ∈ S by
    choose y hy using k
    exact ⟨y, eisensteinSeriesUpperHalfPlane G hy, funext fun i => sub_eq_zero.1 (G.1 _ (by simpa using sub_mem (hy (π i)) (h i)))⟩
  · intro j
    obtain ⟨Q, a, b, d⟩ := eq j
    obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
    refine H (η j) (ψ (optionEquivLeft ℤ _ Q).leadingCoeff) (fun z => d ?_) ?_
    · rw [(map_eq_zero_iff _ (optionEquivLeft ℤ _).injective).1 (Polynomial.leadingCoeff_eq_zero.1 (ind _ (submoduleInProof_220 (p2 _ _ R (2 ^ R)
        ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => (optionEquivLeft_coeff_coeff ℤ Q _ μ).symm.subst (motive := fun a : ℤ => |(a : ℝ)| ≤ _) (a2 _))
        (powBoundUnfold (k := 0) g) ?_ (by positivity)) ((RingHom.congr_fun (ringHom_ext (f := (aeval (R := ℤ) (x ∘ I)).toRingHom)
          (g := (aeval (R := AlgebraicNumbersImpl) x).toRingHom.comp ψ) (by simp) (by simp [ψ])) _).trans z))), map_zero, map_zero]
      exact_mod_cast ((mulLeMax (derivIdealSheafIterate_pow_le (a := R + 1) (b := Fintype.card (Fin s)) (x := R) (by omega) (by omega))
        (derivIdealSheafIterate_pow_le (a := 2) (b := R) (by omega) (by omega))).trans (powBoundUnfold (k := 2) g)).trans Nat.lt_two_pow_self.le
    obtain ⟨P, m, e⟩ := ((aeval (R := AlgebraicNumbersImpl) (η ∘ π)).toRingHom.comp ψ).isIntegralElem_leadingCoeff_mul (optionEquivLeft ℤ _ Q) (η j)
      ((opt _ _ Q).1.trans (by simpa [ψ, Function.comp_def] using b))
    exact ⟨P.map ψ, m.map ψ, (Polynomial.eval₂_map _ _ _).trans e⟩

end PureShimuraBounds.Z.OptMemAlgebraicClosureIffTheory
