import P.SiegelModularVarieties.TangentSpaceHeights.TraceEqMul
import P.SiegelModularVarieties.AnalyticZeroLoci.AlgebraicIndependentIffInjectiveInt
import P.SiegelModularVarieties.AnalyticZeroLoci.PiFinsetCardCons
import P.SiegelModularVarieties.AnalyticZeroLoci.LogHeightCondition

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.IsPrimeMvPolynomialCondition
open Matrix MvPolynomial Function Filter Topology
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma existsDerivationMvPolynomial {κ : Type} [Finite κ] (e : κ → K) (I : Fin s → κ) (h : AlgebraicIndependent ℚ (e ∘ I)) :
    ∃ δ : Fin s → Derivation ℚ K K, mvPolynomialInProof_2 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) := by
  classical
  choose δ hδ using fun a => OptimalSubvarieties.K.algebraMapIdentity_28 ℚ K _ _ h ((1 : Matrix (Fin s) (Fin s) K) a)
  exact ⟨δ, (Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
lemma Pt.optionEquivLeftEqZero {F : Type} [Field F] [CharZero F] {y : L → F} (h : Pt y) (a b c : L) (k e m : ℕ) :
    ev y (a.1 ^ k * b.1 ^ e * c.1 ^ m) = y a ^ k * y b ^ e * y c ^ m := by
  have := h.mNePolynomial (X a ^ k * X b ^ e * X c ^ m)
  rwa [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, aeval_X,
    aeval_X, aeval_X] at this
variable [Fintype L] {ι : Type} [Fintype ι] (j : K →+* ℂ)
lemma subringGtPow_3 (p1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (aevalMemSubmodule : IdealMvPolynomialCondition_28) (ib : IdealMvPolynomialCondition_7) (S : mvPolynomialInProof_2 δ L₀ w) (hL : Ls δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (g0Impl : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl fun a : L => j a, ∃ y ∈ Yv fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ Yv fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ Yv (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (morGt y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ morGt y (x₁ a) ≤ B) →
        ‖f y‖ * morGt y (u c) ^ k * morGt y (rangeNatDegree_2 δ x₁) ^ e ≤ C * B ^ e' * morGt y (rangeNatDegree_2 δ x) ^ a) :
    ∃ A ∉ idealMvPolynomial_5 AlgebraicNumbersImpl fun a : L => j a, ∃ b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl fun a : L => j a,
      (∀ y ∈ Yv fun a : L => j a, eval y b ≠ 0 → ‖eval y A / eval y b‖ ≤ C * (1 + ‖y‖) ^ (e' + a)) ∧
      ∀ (R : Set L) (x x₁ : Fin s → L) c (p q : L), SubringLamCondition δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) → p.1 = rangeNatDegree_2 δ (x₁ ·) →
        q.1 = (rangeNatDegree_2 δ (x ·))⁻¹ → ∃ Q, PureShimuraBounds.Z.subringInProof_21 (fun a : L => j a) (A * (X (u c) ^ k * X p ^ e * X q ^ a)) b R Q := by
  classical
  have pr := (p1 L AlgebraicNumbersImpl fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ Ls δ L₀ (n + 1), q ∈ subringPadicAlgCl L := fun q c => rangeIffCoeff (hL c)
  have le : ∀ y ∈ Yv fun a : L => j a, ∀ q ∈ L, morGt y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((polynomialEqEval j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  have grImpl : ∀ y ∈ Yv fun a : L => j a, eval y g ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ (e' + a) := fun y hy g1 => by
    obtain ⟨x, t, valuationLePow⟩ := (H y hy g1).2
    have V := (polynomialEqEval j hy).polynomialMvPolynomial_3 (NormedField.toAbsoluteValue ℂ)
    have := valuationLePow c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.ackMembership, show morGt y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.supportedMembership_3 fun a => (t.1 a).1))) a)
      (by positivity))
  obtain ⟨A, b, b0Impl, hb⟩ := aevalMemSubmodule L _ g f (e' + a) C pr (pNotMemAlgebraicNumbers artinLSeriesLocalResolutionDataEq g0Impl) fun y hy g1 => ⟨grImpl y hy g1, (H y hy g1).1⟩
  refine ⟨A, ?_, b, b0Impl, fun y hy b1Impl => (hb y hy b1Impl).2 ▸ grImpl y hy (hb y hy b1Impl).1, fun R x' x₁ c p q o hp hq =>
    ib L _ _ b R pr b0Impl fun B => ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy b1Impl hB => ?_⟩⟩
  · obtain ⟨y, hy, b1Impl, f1⟩ := nz b b0Impl
    exact pNotMemAlgebraicNumbers hy fun c => f1 (by rw [(hb y hy b1Impl).2, c, zero_div])
  obtain ⟨x, matrixAddBoundGt, valuationLePow⟩ := (H y hy (hb y hy b1Impl).1).2
  have pt := polynomialEqEval j hy
  have V := pt.polynomialMvPolynomial_3 (NormedField.toAbsoluteValue ℂ)
  have hB' : ∀ q ∈ Subtype.val '' R, morGt y q ≤ max 1 B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg norm (pt.val q)).trans_le ((hB q hq).trans (le_max_right _ _))
  obtain ⟨f1, f2⟩ := S.prodIdentity_23 V r1 (fun a => x a ∉ Subtype.val '' R) fun a => (matrixAddBoundGt.1 a).1
  have f3Impl := hB' _ (o.valuationBound _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, o.sg _ (matrixAddBoundGt.1 a).1 c]⟩)
  rw [div_eq_mul_inv, show morGt y _ = _ from V.mul _ (r1 _ (S.supportedMembership_3 f1)) _ (r1 _ (S.inv' _ _ (S.supportedMembership_3 fun a => (o.m a).1)))] at f3Impl
  have f4 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
    (fun a _ => by split_ifs <;> positivity) fun a _ => by
      split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (matrixAddBoundGt.1 a).2]))) (V.nn _)).trans f3Impl
  rw [map_mul, mul_div_right_comm, ← (hb y hy b1Impl).2]
  simp only [map_mul, map_pow, eval_X, norm_mul, norm_pow, ← mul_assoc]
  rw [← pt.val p, ← pt.val q, ← pt.val (u c), hp, hq]
  refine (mul_le_mul_of_nonneg_right (valuationLePow c _ _ (le_max_left 1 B) fun a => ⟨(o.m a).2.1, hB' _ (o.m a).2.2⟩)
    (pow_nonneg (norm_nonneg _) a)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (norm_nonneg _)) f4 a) (by positivity)
end PureShimura.Z.IsPrimeMvPolynomialCondition

namespace PureShimuraBounds.Z.MulDivRightCommIsAlgClosedTheory
open PureShimura PureShimura.Z PureShimura.H MvPolynomial
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
variable {κ σ : Type} {η : κ → ℂ} {R : ℕ}
theorem algebraicIndependentEqZero [Finite κ] (pr : (idealMvPolynomial_5 AlgebraicNumbersImpl η).IsPrime) {a b a' b' : MvPolynomial κ ℂ} {S Q} (n : b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η)
    (e : a * b' - a' * b ∈ idealMvPolynomial_5 AlgebraicNumbersImpl η) (h : subringInProof_21 η a b S Q) : subringInProof_21 η a' b' S Q := by
  refine ⟨h.1, fun y hy b1Impl => ?_⟩
  obtain ⟨W, N, k⟩ : ∃ (W : MvPolynomial κ ℂ) (N : ℕ), ∀ x : κ → ℂ, eval x b' ≠ 0 →
      eval x W = eval x b' ^ N * Q.eval₂ (eval fun j : S => x j) (eval x a' / eval x b') := by
    refine ⟨((Q.map (rename Subtype.val).toRingHom).scaleRoots b').eval a', (Q.map (rename Subtype.val).toRingHom).natDegree, fun x u => ?_⟩
    have := Polynomial.scaleRoots_eval₂_mul (p := Q.map (rename (Subtype.val : S → κ)).toRingHom) (eval x) (eval x a' / eval x b') b'
    rw [mul_div_cancel₀ _ u, Polynomial.eval₂_hom, Polynomial.eval₂_map] at this
    exact this.trans (congrArg (_ * Q.eval₂ · _) (RingHom.ext fun P => eval_rename _ _ P))
  have m : b * (b' * W) ∈ idealMvPolynomial_5 AlgebraicNumbersImpl η := by
    rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.2 fun x hx => show eval x _ = 0 from by_contra fun c => ?_
    rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero, not_or, not_or] at c
    have v : eval x (a * b' - a' * b) = 0 := hx _ e
    rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff c.1 c.2.1] at v
    exact c.2.2 (by rw [k x c.2.1, ← v, h.2 x hx c.1, mul_zero])
  have v : eval y (b' * W) = 0 := hy _ ((pr.mem_or_mem m).resolve_left n)
  rw [map_mul, k y b1Impl] at v
  exact (mul_eq_zero.1 ((mul_eq_zero.1 v).resolve_left b1Impl)).resolve_left (pow_ne_zero _ b1Impl)
theorem evalEqMatrix (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (map (algebraMap ℤ ℂ) P) = aeval x P := eval_map _ _ _
theorem matrixIff_4 {P : MvPolynomial σ ℤ} (h : matrixInProof_9 R P) : matrixInProof_9 R (map (algebraMap ℤ ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) h.1, fun m => by rw [coeff_map]; exact K.P.algebraMapIff_2 _ (h.2 m)⟩
theorem aevalIdentity_14 {k : snocLast} (x : σ → k) (P : MvPolynomial σ ℤ) : ((aeval x P : k) : ℂ) = aeval (fun i => (x i : ℂ)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
attribute [local irreducible] A
variable (b : ContainsSpecialLinearImpl R)
include b
theorem ackBound {m i e s t E : ℕ} (l : m + i + e ≤ R) (l' : s ≤ R) (hE : E = 3 ^ i * e) (ht : t = 2 * E * s + s + 1) :
    t * i + 1 + (2 * s * E + (m * t + E)) + (t + E + (m * t + E)) ≤ A 1 R := by
  subst ht hE
  have : K.mulIdentity (K.cardGt b) m 0 := ⟨show m ≤ R by omega⟩
  have : K.mulIdentity (K.cardGt b) i 0 := ⟨show i ≤ R by omega⟩
  have : K.mulIdentity (K.cardGt b) e 0 := ⟨show e ≤ R by omega⟩
  have : K.mulIdentity (K.cardGt b) s 0 := ⟨l'⟩
  exact K.containsSpecialLinearIntermediate b _
theorem castAddEqV : R + R + R + R ≤ A 1 R := K.containsSpecialLinearIntermediate b _
variable [Fintype σ]
theorem isTranscendenceBasisEqTrdeg (n : Fintype.card σ ≤ R) {p : Set σ × σ × σ × σ → Prop} [Fintype {u // p u}] : Fintype.card {u // p u} ≤ A 1 R := by
  classical
  have : K.mulIdentity (K.cardGt b) (Fintype.card σ) 0 := ⟨n⟩
  refine (Fintype.card_subtype_le p).trans ?_
  simp only [Fintype.card_prod, Fintype.card_set]
  exact K.containsSpecialLinearIntermediate b _
variable (s1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring)
include s1
theorem matrixAlgebraMap_12 {P : MvPolynomial σ ℤ} {D B : ℕ} (h : submoduleInProof_10 P D B) (d : D ≤ R) (l : B ≤ R) : matrixInProof_9 R (map (algebraMap ℤ ℂ) P) :=
  matrixIff_4 ⟨(s1 σ P D B h).1.trans d, fun m => AckLeAckLtAckRightTheory.subringInProof_14 (K := ℤ) (c := P.coeff m)
    (by exact_mod_cast ((s1 σ P D B h).2 m).trans (Nat.cast_le.2 l)) (K.P.starIdentity b)⟩
theorem submoduleMonomial (x y z : σ) {i j k : ℕ} (l : i + j + k ≤ R) : matrixInProof_9 R (X x ^ i * X y ^ j * X z ^ k : MvPolynomial σ ℂ) := by
  have := matrixAlgebraMap_12 b s1 (P := X x ^ i * X y ^ j * X z ^ k) (B := 1) (fun t ρ p u => by
    have : 0 ≤ ρ := zero_le_one.trans p
    simp only [map_mul, map_pow, aeval_X, norm_mul, norm_pow, pow_add, Nat.cast_one, one_mul]
    gcongr <;> exact u _) l (K.P.starIdentity b)
  simpa only [map_mul, map_pow, map_X] using this
theorem aevalEqPderiv (s3Impl : SiegelModularVarieties.IntegralClosureBounds.subIff) {Q : MvPolynomial κ ℤ} (h : submoduleInProof_10 Q R (2 ^ R)) (f : κ → σ) (c : κ) :
    matrixInProof_9 (A 1 R) (map (algebraMap ℤ ℂ) (rename f (pderiv c Q))) :=
  matrixAlgebraMap_12 (logLePow_3 b (rBound_3 1 R)) s1 (B := 2 ^ R * 2 ^ R) (fun t ρ p u => by
    rw [aeval_rename]; push_cast; exact (s3Impl _ _ _ _ c).1 h _ ρ p fun i => u _) (rBound_3 1 R) (K.containsSpecialLinearIntermediate b _)
end PureShimuraBounds.Z.MulDivRightCommIsAlgClosedTheory

namespace PureShimuraBounds.Z.MulDivRightCommIsAlgClosedTheory
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10 Indep)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2)
open Module (finrank)
open Height (logHeight logHeight₁)
open IsPrimeMvPolynomialCondition (mvPolynomialInProof_2 Ls rangeNatDegree_2 traceEqMul_2)
attribute [local irreducible] A
theorem top (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (existsCastSubmatrix : PlaceMaxPrimeCondition) {k : snocLast} [NumberField k] {ι : Type} [Fintype ι] {s n R t E a m : ℕ}
    {δ : Fin s → Derivation ℚ ℂ ℂ} {L L₀ : Set ℂ} [Fintype L] {I : Fin s → L} (S : mvPolynomialInProof_2 δ L₀ (Subtype.val ∘ I)) (hL : Ls δ L₀ (n + 1) ⊆ L)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) {Y : L → k} (hx : (fun q => (Y q : ℂ)) ∈ Yv fun a : L => RingHom.id ℂ a)
    (hI : ∀ a, I a ∈ Set.range u) {Q : L → MvPolynomial (Option (Fin s)) ℤ} (hQ : ∀ q, submoduleInProof_10 (Q q) R (2 ^ R) ∧
      aeval (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q) = 0 ∧ aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv none (Q q)) ≠ 0)
    {z : k} (z0 : z ≠ 0) (ht : t = 2 * E * s + s + 1) (b : ContainsSpecialLinearImpl R) (l : s + Fintype.card L + a + m ≤ R) (ind : Indep (Y ∘ I) (A 4 R))
    (H : ∀ (v : AbsoluteValue k ℝ) (τ : ℝ), 0 ≤ τ → (∀ p q, v (p + q) ≤ Real.exp τ * max (v p) (v q)) → ∀ (x x₁ : Fin s → L) c (p q : L),
      IsPrimeMvPolynomialCondition.SubringLamCondition δ L₀ n (Subtype.val '' {q | v (Y q) ≤ 1}) (x ·) (x₁ ·) → p.1 = rangeNatDegree_2 δ (x₁ ·) → q.1 = (rangeNatDegree_2 δ (x ·))⁻¹ →
        v (z * (Y (u c) ^ t * Y p ^ E * Y q ^ a)) ≤ Real.exp (m * τ)) :
    sInfAlg (fun c => (Y (u c) : ℂ)) ≤ A 4 R * (logDiscr_2 k + finrank ℚ k) := by
  classical
  have pt : IsPrimeMvPolynomialCondition.Pt Y := fun P hP => k.val.injective ((OptimalSubvarieties.ThetaGaloisOrbits.polynomialIdentity_3 k.val Y P).symm.trans (IsPrimeMvPolynomialCondition.polynomialEqEval (RingHom.id ℂ) hx P hP))
  have existsEqNegOfNatSmul : ∀ P : MvPolynomial L ℤ, aeval Subtype.val P = 0 → aeval Y P = 0 := fun P e => Subtype.ext ((aevalIdentity_14 Y P).trans (aevalEqZero_30 hx P e))
  let D : Option (Fin s) → L → k := fun c q => aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv c (Q q))
  have de : ∀ c (q : L), q.1 ∈ Ls δ L₀ n → IsPrimeMvPolynomialCondition.ev Y (δ c q) = -D (some c) q / D none q := fun c q h => by
    have := existsEqNegOfNatSmul (X ⟨_, hL (S.kaehlerDifferentialMembership h c)⟩ * rename (fun o : Option _ => o.elim q I) (pderiv none (Q q)) +
      rename (fun o : Option _ => o.elim q I) (pderiv (some c) (Q q))) (by
        have := hMap_28.differentialEqAevalAeval (d := δ c) (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q)
        have e : ∀ b, δ c ((Subtype.val ∘ I) b) = if c = b then 1 else 0 := fun b => (congrFun₂ S.dual c b).trans one_apply
        rw [(hQ q).2.1, map_zero, Fintype.sum_option] at this
        simp only [Option.elim_some, Option.elim_none, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        rw [map_add, map_mul, optionEquivLeftEqAeval_5, optionEquivLeftEqAeval_5, aeval_X, mul_comm]; exact this.symm)
    rw [map_add, map_mul, optionEquivLeftEqAeval_5, optionEquivLeftEqAeval_5, aeval_X] at this
    exact (pt.val ⟨_, hL (S.kaehlerDifferentialMembership h c)⟩).trans (eq_div_of_mul_eq (hQ q).2.2 (eq_neg_of_add_eq_zero_left this))
  let x : ∀ b, traceEqMul_2 ι (s := s) b → k := Option.rec (fun c => Y (u c)) fun b => ![b.elim z fun a => Y (I a), b.elim z fun _ => 1]
  have y1Impl : Y (u c₀) = 1 := by rw [← pt.val, u0]; simpa using pt.mNePolynomial 1
  have bddSigmaLe : ∀ b, x b ≠ 0 := by
    rintro (_ | _ | a) c
    exacts [one_ne_zero (y1Impl.symm.trans (congrFun c c₀)), z0 (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := existsCastSubmatrix k s R a m L _ (traceEqMul_2 ι) (Y ∘ I) Y (fun c q => -D (some c) q / D none q) Q x
    (fun b => b.elim t fun b => b.elim 1 fun _ => -(2 * E)) b l
    (fun q => ⟨(hQ q).1, (optionEquivLeftEqAeval_5 Y q _).symm.trans (existsEqNegOfNatSmul _ ((optionEquivLeftEqAeval_5 _ q _).trans (hQ q).2.1)), (hQ q).2.2, fun c =>
      (congrArg (· + _) (div_mul_cancel₀ _ (hQ q).2.2)).trans (neg_add_cancel _)⟩) ind bddSigmaLe fun v τ t0 hvImpl => by
      obtain ⟨y, y1Impl, y2, hRLeY⟩ := IsPrimeMvPolynomialCondition.logDistinct_2 S hL pt u u0 v z0 (E := m * τ) (t := t) (e := E) (a := a) (r := 1) fun y y₁ c o => by
        have := H v τ t0 hvImpl y y₁ c ⟨_, hL (S.supportedMembership_3 fun a => IsPrimeMvPolynomialCondition.mono (Nat.zero_le _) (o.m a).2.1)⟩
          ⟨_, hL (S.inv' _ _ (S.supportedMembership_3 fun a => (o.m a).1))⟩ o rfl rfl
        rw [← pt.optionEquivLeftEqZero] at this
        rwa [pow_one]
      have e : IsPrimeMvPolynomialCondition.ev Y (rangeNatDegree_2 δ (y ·)) = (of fun a b => -D (some a) (y b) / D none (y b)).det :=
        (pt.det fun a b => IsPrimeMvPolynomialCondition.rangeIffCoeff (hL (S.kaehlerDifferentialMembership (y1Impl b).1 a))).trans (congrArg det (Matrix.ext fun a b => de a _ (y1Impl b).1))
      have z1Impl : ∀ b, Real.posLog (v (Y (y b))) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (y1Impl b).2)
      have s1 : ∀ b, ⨆ c, v (x (some b) c) = _ := fun b => IsPrimeMvPolynomialCondition.maxIdentity_7 v _ _
      refine ⟨y, e ▸ y2, ?_⟩
      simp only [e, Function.comp_apply, pt.val, Nat.cast_one, one_mul, mul_one] at hRLeY
      simp only [Fintype.sum_option, s1, z1Impl, Option.elim_some, Option.elim_none, max_self, map_one, mul_zero, Finset.sum_const_zero, sub_zero]
      push_cast
      rw [one_mul]
      exact hRLeY
  have a1 := Height.logHeight_nonneg (x (some none))
  have a2 : ∀ a, logHeight (x (some (some a))) ≤ logHeight (x none) := fun a => by
    obtain ⟨c, hc⟩ := hI a
    exact (congrArg (logHeight (ι := Fin 2)) (funext (Fin.forall_fin_two.2 ⟨congrArg Y hc.symm, y1Impl.symm⟩))).trans_le
      (Height.logHeight_comp_le ![c, c₀] fun c => Y (u c))
  have a3 : ∑ a, logHeight (x (some (some a))) ≤ s * logHeight (x none) :=
    (Finset.sum_le_card_nsmul _ _ _ fun a _ => a2 a).trans_eq (by simp)
  have a4Impl : ∑ c, logHeight₁ ((Y ∘ I) c) = ∑ a, logHeight (x (some (some a))) :=
    Finset.sum_congr rfl fun a _ => Height.logHeight₁_eq_logHeight _
  rw [a4Impl, ht] at key
  simp only [Fintype.sum_option, Option.elim_some, Option.elim_none, ← Finset.mul_sum] at key
  push_cast at key
  refine (OptimalSubvarieties.ThetaGaloisOrbits.finrankEqHeight h0 (bddSigmaLe none)).trans_le ((div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2 ?_)
  linarith [mul_le_mul_of_nonneg_left a3 E.cast_nonneg]
end PureShimuraBounds.Z.MulDivRightCommIsAlgClosedTheory
