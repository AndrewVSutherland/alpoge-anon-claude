import P.PureShimuraBounds.ModelsAndOptimalHeights.EvalRenameVanishingIdeal
import P.PureShimuraBounds.ModelsAndOptimalHeights.ForallMemImageTotalDegreeRenameLe
import P.PureShimuraBounds.ModelsAndOptimalHeights.UpForallMemRange
import P.PureShimuraBounds.AlgebraicPointConditions.ChBack

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory.EvalSubmoduleCondition
open PureShimura MvPolynomial NeIffEvalMvPolynomialTheory PureShimuraBounds.AlgebraicNumbersMatrixIntermediate PureShimuraBounds.K ValInvImpTheory Q.H
open SepSmulRightInjectiveTheory.OfNatLeRelIndexTheory (mapMulMulAssocEq aevalEqSupport)

theorem bindLeTotalDegree_7 {σ τ : Type} {R : ℕ} {P : σ → MvPolynomial τ ℂ} (h : ∀ i, (P i).totalDegree ≤ R) (H : MvPolynomial σ ℂ) :
    (bind₁ P H).totalDegree ≤ R * H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d m => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))) ?_)
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree m)
theorem mvPolynomialIff (x : ℕ) : A 9 (ackermannBound x) ≤ ackermannBound (x + 1) := by
  have : ∀ j m y, ack m (y + j) ≤ ack (m + j) y := fun j => j.rec (fun _ _ => le_rfl) fun j i m y =>
    (ack_succ_right_le_ack_succ_left m (y + j)).trans ((i _ y).trans_eq (by rw [Nat.add_right_comm, Nat.add_assoc m j]))
  exact (J.ackBound_14 6 9 _).trans ((this 9 7 _).trans ((ack_mono_left _ (by decide)).trans_eq (ack_succ_succ 19 (x + 9)).symm))
theorem algebraMapMemV {x y : ℕ} (h : x < y) : ackermannBound x + 1 ≤ ackermannBound y := ack_strictMono_right 20 (Nat.add_lt_add_right h 9)
attribute [local irreducible] A ackermannBound
variable (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : B.GaussianRealDistCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix)
include lv fr ho
theorem isHomogeneousMemAlgebraMap {D : Dt} {r k : ℕ} {θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} {Γ} (le : Γ ≤ D.subMembership 1) (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i)) :
    ∃ φ, ∀ y ∈ D.X, cone D.L D.y₀ θ {y} = NeIffEvalMvPolynomialTheory.addSubgroupLam {y} φ := by
  obtain ⟨d, d0, derivationRatFunc_2, up', -⟩ := mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho le
  choose φ _ p2 using fun i => up' _ _ (h i)
  have finsuppStrictBound := fun y F h => pow_ne_zero k (d0 y F h)
  have f3Impl : ∀ y F, IsFrame D.L D.y₀ y F → (φ · y) = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  refine ⟨fun y i => φ i y, fun y u => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, rfl, F, h, s, s0, e⟩
    exact ⟨_, rfl, _, div_ne_zero s0 (finsuppStrictBound _ F h), by beta_reduce; rw [f3Impl _ F h, smul_smul, div_mul_cancel₀ _ (finsuppStrictBound _ F h)]; exact e⟩
  · rintro ⟨_, rfl, s, s0, e⟩
    exact (derivationRatFunc_2 _ u).elim fun F h => ⟨_, rfl, F, h, _, mul_ne_zero s0 (finsuppStrictBound _ F h), by beta_reduce at e; rw [e, f3Impl _ F h, smul_smul]; rfl⟩
include isHomogeneousIdentity evalEqOne n1
theorem fin : MvPolynomialEvalCondition_4 := fun isUnitComap mapDomainEqDegree leCiSupBddAboveRangeLe n L J M s m sl M0 M3Impl l Γ ixImpl r' Θ isOfFinOrderInProof_8 m₀ => by
  obtain ⟨R, R1Impl, k, B, r, θ, ζ, 𝒬, lamBinEntropy, finsuppAntidiagIffDegree, q1Impl, q2Impl⟩ := mapDomainEqDegree n L J M s m sl M0 M3Impl l Γ ixImpl r' Θ isOfFinOrderInProof_8 m₀
  obtain ⟨fromBlocksIdentity, el⟩ := leCiSupBddAboveRangeLe n L J M R m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 M3Impl (l.trans k) r θ ζ finsuppAntidiagIffDegree
  have m1 : congruenceSubgroup L J M ≤ congruenceSubgroup L J 1 := fun _ u => mvPolynomialInProof_2.subMembershipMembership (D := ⟨n, L, J, m⟩) lv (mvPolynomialInProof_2.subgroupEquiv_2 (M := M) lv u)
  obtain ⟨φ, c1⟩ := finsuppAntidiagIffDegree.form.elim fun _ u => isHomogeneousMemAlgebraMap (D := ⟨n, L, J, m⟩) lv fr ho m1 u.2.2.1
  obtain ⟨Z, c2⟩ := lamBinEntropy.form.elim fun _ u => isHomogeneousMemAlgebraMap (D := ⟨n, L, J, m⟩) lv fr ho (inf_le_right.trans m1) u.2.2.1
  have z1Impl : ∀ y ∈ hermitianDomain L J, Z y ∈ cone L J Θ {y} := fun y u => (c2 y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
  have q3Impl : ∀ y ∈ hermitianDomain L J, ∀ x ∈ cone L J Θ {y}, ∀ P ∈ 𝒬, ∃ t : ℂ, matrixInProof_44 P x = t • φ y := fun y u x w P p =>
    ((q2Impl y u x w).1 P p).elim (fun e => ⟨0, e.trans (zero_smul _ _).symm⟩) fun e => by
      obtain ⟨_, rfl, t, -, e⟩ := (c1 y u).le e
      exact ⟨t, e⟩
  have hc : ∀ j (G : MvPolynomial (Fin r) ℂ), (homogeneousComponent j G).IsHomogeneous j := homogeneousComponent_isHomogeneous
  have im : ∀ y ∈ hermitianDomain L J, ∀ G, (∀ x ∈ cone L J θ {y}, eval x G = 0) ↔
      ∀ P ∈ 𝒬, ∀ j ≤ G.totalDegree, ∀ x ∈ cone L J Θ {y}, eval (matrixInProof_44 P x) (homogeneousComponent j G) = 0 := fun y u G => by
    refine ⟨fun h P p j o x w => (q3Impl y u x w P p).elim fun t e => ?_, fun h x w => ?_⟩
    · rw [e, OptimalSubvarieties.mvPolynomialIdentity_2 (hc j G), (aevalNeIdeal G _).1 (fun s z => h _ ((c1 y u).ge ⟨y, rfl, s, z, rfl⟩)) j o, mul_zero]
    obtain ⟨P, p, a⟩ := (q2Impl y u _ (z1Impl y u)).2
    obtain ⟨t, e⟩ := q3Impl y u _ (z1Impl y u) P p
    obtain ⟨_, rfl, s, z, rfl⟩ := (c1 y u).le w
    refine (aevalNeIdeal G _).2 (fun j o => ?_) s z
    have := h P p j o _ (z1Impl _ u)
    rw [e, OptimalSubvarieties.mvPolynomialIdentity_2 (hc j G)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (e ▸ a)))
  have submatrixIdentity_16 : ProjectiveModel L J Θ (Γ ⊓ congruenceSubgroup L J M) (ackermannBound s) ζ := ⟨lamBinEntropy.card.trans R1Impl.le, lamBinEntropy.form.imp fun _ u => ⟨u.1, u.2.1.trans R1Impl.le, u.2.2⟩, lamBinEntropy.ne,
    lamBinEntropy.sep, lamBinEntropy.alg.imp fun _ u => ⟨u.1, castLeSubmoduleCompletion u.2.1 R1Impl.le, u.2.2⟩, lamBinEntropy.eqn.imp fun _ => Exists.imp fun _ u => ⟨fun P p => castLeSubmoduleCompletion (u.1 P p) R1Impl.le, u.2⟩⟩
  suffices h : _ ∧ _ from ⟨ζ, submatrixIdentity_16, h.1, h.2, zilberPinkHeightsEqToL (D := ⟨n, L, J, m⟩) lv fr ho isHomogeneousIdentity evalEqOne n1 isUnitComap sl.1 M0 ixImpl submatrixIdentity_16 h.1 h.2⟩
  have b0Impl : 65536 ≤ R := B
  refine ⟨fun V c => ⟨isUnitComap n L J r' Θ _ _ ζ Γ V lamBinEntropy inf_le_left c, fun δ d e K e0 f z matrixInProof_23 => ?_⟩, fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have kkImpl := fun P p i d => IntermediateField.adjoin_simple_le_iff.2 z ((q1Impl P p i).2 d)
    have comapIffValuation : UniformlyEncardCondition L J θ (Γ ⊓ congruenceSubgroup L J M) Θ K R := ⟨lamBinEntropy.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, lamBinEntropy.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := lamBinEntropy.eqn
      have w := fun P x => aevalEqSupport (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := z1Impl y u
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ cone L J Θ (hermitianDomain L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ NeIffEvalMvPolynomialTheory.addSubgroupLam {y'} Z := (c2 y' u').le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      obtain ⟨P, p, o⟩ := (q2Impl y u _ (z1Impl y u)).2
      obtain ⟨a, e1⟩ := q3Impl y u _ (z1Impl y u) P p
      obtain ⟨b, e2⟩ := q3Impl y' u' _ ⟨y', rfl, b'⟩ P p
      have e3Impl : matrixInProof_44 P (σ ∘ Z y) = σ ∘ matrixInProof_44 P (Z y) := funext fun i => by
        have : MvPolynomial.map σ.toRingHom (P i) = P i := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (fx _ (kkImpl P p i d))
        exact (congrArg (eval (σ ∘ Z y)) this.symm).trans ((eval_map _ _ _).trans (eval₂_comp σ.toRingHom (Z y) (P i)).symm)
      have a0 := (map_ne_zero σ).2 (left_ne_zero_of_smul (e1 ▸ o))
      have b0Impl : b ≠ 0 := fun v => o (_root_.funext fun i => σ.injective ((congrFun (e3Impl.symm.trans e2) i).trans (by simp [v])))
      refine ⟨_, u', (congrArg _ (c1 _ u)).trans ((mapMulMulAssocEq σ (div_ne_zero b0Impl a0) (_root_.funext fun i => ?_)).trans (c1 _ u').symm),
        (congrArg _ (c2 _ u)).trans ((mapMulMulAssocEq σ t0 e).trans (c2 _ u').symm)⟩
      have := congrFun (e3Impl.symm.trans e2) i
      rw [e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]
      exact (map_mul σ _ _).symm.trans this⟩
    obtain ⟨a1, a2, a3⟩ := SubgroupEqDivIffTheory.OfNatLeRelIndexTheory.impCastMul fromBlocksIdentity (lt_of_lt_of_le (by omega) (sBound_7 R)) (matrixValuationSubring.mono R1Impl.le) Γ
      ⟨ixImpl.1, ixImpl.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z comapIffValuation matrixInProof_23
    have oneMemPow : ∀ e, (R : ℝ) * towerBound n (ackermannBound R) δ e ≤ towerBound n (ackermannBound (ackermannBound s)) δ e := fun e => by
      exact_mod_cast SubgroupEqDivIffTheory.OfNatLeRelIndexTheory.mulLeSubmodule_4 n δ e (sBound_7 R) le_rfl (algebraMapMemV R1Impl)
    have powBoundInProof : ∀ e, (towerBound n (ackermannBound R) δ e : ℝ) ≤ towerBound n (ackermannBound (ackermannBound s)) δ e := fun e =>
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))).trans (oneMemPow e)
    have d0 := Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right (powBoundInProof e) d0), fun W o => ⟨?_, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q =>
      ⟨fun x m i => (q.1 x m i).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d.cast_nonneg) (mul_le_mul_of_nonneg_right (powBoundInProof 1) d.cast_nonneg) _), q.2⟩⟩⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨{H | ∃ G ∈ 𝒢, ∃ P ∈ 𝒬, ∃ j ≤ G.totalDegree, H = bind₁ P (homogeneousComponent j G)}, ?_, g2.trans (Set.ext fun y =>
      and_congr_right fun u => ⟨fun h => ?_, fun h G g => (im y u G).2 fun P p j o x w =>
        (OptimalSubvarieties.evalIdentity_8 _ _ _).symm.trans (h _ ⟨G, g, P, p, j, o, rfl⟩ x w)⟩)⟩, c⟩ <;> rintro _ ⟨G, g, P, p, j, o, rfl⟩
    · refine ⟨(Nat.cast_le.2 ((bindLeTotalDegree_7 (fun i => (q1Impl P p i).1.1) _).trans (Nat.mul_le_mul_left _ ((hc j G).totalDegree_le.trans o)))).trans ?_,
        coeffIff_3.1 (bindInProof_2 (homogeneousComponentMembership j (coeffIff_3.2 (g1 G g).2)) fun i => coeffIff_3.2 (kkImpl P p i))⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (g1 G g).1 R.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (oneMemPow e) d0))
    · exact fun x w => (OptimalSubvarieties.evalIdentity_8 _ _ _).trans ((im y u G).1 (h G g) P p j o x w)
  obtain ⟨η, ⟨P₀, p⟩, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  have E : A 9 (ackermannBound (ω + R)) ≤ ackermannBound (ω + ackermannBound s) := (mvPolynomialIff _).trans (matrixValuationSubring.mono (by omega))
  have IsDomainIsDiscreteValuationRing_3 : R ≤ ackermannBound (ω + R) := le_add_self.trans (sBound_7 _)
  beta_reduce at p x ⊢
  generalize ackermannBound (ω + R) = N, ackermannBound (ω + ackermannBound s) = E' at E IsDomainIsDiscreteValuationRing_3 p x ⊢
  have BN : ContainsSpecialLinearImpl N := B.trans IsDomainIsDiscreteValuationRing_3
  have B' := factorialBound (j := 4) BN
  obtain ⟨-, -, ξ, a1, -, -, a3, -⟩ := ForAllDataInProof.detIdentity_2 _ {z | IsAlgebraicSubringCondition (A 4 N) z} B' fun _ h => h
  have e : A 1 (A 4 N) ≤ A 1 (A 4 N) := le_rfl
  have e' : A 5 (A 4 N) ≤ E' := addIdentity_4.le.trans E
  refine ⟨ξ, algebraMapEqZero_3 (AckLeAckLtAckRightTheory.subringMono a1 ((ValInvImpTheory.up e).trans e')), {H | TotalDegreeCondition E' H ∧ ∀ v ∈ fixedFieldMemIcc (congruenceSubgroup L J M) S, ∀ x ∈ cone L J Θ {v},
    aeval (fun o => o.elim ξ x) H = 0}, fun _ => And.left, Set.ext fun v => ⟨fun h => ⟨(y.le h).1, fun H g => g.2 v h⟩, fun h =>
      y.ge ⟨h.1, fun G g => ?_⟩⟩⟩
  obtain ⟨G', g1, g2⟩ := matrixEqAeval_2 BN (finsuppAntidiagIffDegree.card.trans IsDomainIsDiscreteValuationRing_3) (NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory.valuationSubringCardGt BN p.1 p.2.1 p.2.2) (x G g)
  refine fun x₁ o₁ => (g2 x₁).symm.trans ((im v h.1 G').2 (fun P p' j o w w' => ?_) x₁ o₁)
  obtain ⟨Q, s1, s2⟩ := qBound_2 (factorialBound (j := 3) BN) ((Fintype.card_fin r').trans_le (powIdentity_2 (lamBinEntropy.card.trans IsDomainIsDiscreteValuationRing_3)))
    ((Fintype.card_fin r).trans_le (powIdentity_2 (finsuppAntidiagIffDegree.card.trans IsDomainIsDiscreteValuationRing_3))) (fun i => matrixInProof_151 (q1Impl P p' i).1 (powIdentity_2 IsDomainIsDiscreteValuationRing_3)) (H := homogeneousComponent j G')
    ⟨(hc j G').totalDegree_le.trans (o.trans g1.1), fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [g1.2 d, AckLeAckLtAckRightTheory.subringCard (coeffEqSupport BN (by decide))]⟩
  obtain ⟨H, h1, h2⟩ := finrankIdentity_2 ForAllDataInProof.denIsIntegral a3 (R := E') ((ValInvImpTheory.up (ValInvImpTheory.ad B' e (powIdentity_2 le_rfl))).trans e') ((ValInvImpTheory.up (evalGtIdentity B' (traceEqZero B' e) (ValInvImpTheory.up e))).trans e')
    (matrixInProof_151 s1 addIdentity_4.le)
  exact (s2 w).symm.trans ((h2 w).1 (h.2 H ⟨h1, fun t u z z' => (h2 z).2 ((s2 z).trans ((im t (y.le u).1 G').1
    (fun x o => (g2 x).trans ((y.le u).2 G g x o)) P p' j o z z'))⟩ w w'))
end PureShimuraBounds.RelIndexSepTheory.EvalSubmoduleCondition
