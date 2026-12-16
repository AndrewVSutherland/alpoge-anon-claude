import Mathlib
import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions
open PureShimura.GradedRingModels

theorem sumIdentity_677 {F : Type} [Field F] {ι : Type} (s : Finset ι) (r : ι → F)
    (e : ι → Derivation ℤ F F) (x : F) :
    (∑ a ∈ s, r a • e a) x = ∑ a ∈ s, r a * e a x := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
    smul_eq_mul]

theorem sumIdentity_598 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Derivation ℤ Ω Ω) :
    ∃ c : Fin n → Ω, ∀ f : F, D (φ f) = ∑ a, c a * φ (d a f) := by
  letI : Algebra F Ω := φ.toAlgebra
  let Λ : KaehlerDifferential ℤ F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun a => (d a).liftKaehlerDifferential
  have hΛ : ∀ f : F, Λ (KaehlerDifferential.D ℤ F f) = fun a => d a f := by
    intro f; funext a
    simp only [Λ, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  have hkerImpl : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ω hω
    have hallImpl : ∀ μ : Module.Dual F (KaehlerDifferential ℤ F), μ ω = 0 := by
      intro μ
      have hμ : μ = ∑ a, d.repr (μ.compDer (KaehlerDifferential.D ℤ F)) a •
          (d a).liftKaehlerDifferential := by
        refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ F) (fun x => ?_)
        have h1 : μ (KaehlerDifferential.D ℤ F x) = (μ.compDer (KaehlerDifferential.D ℤ F)) x := rfl
        conv_lhs => rw [h1, ← d.sum_repr (μ.compDer (KaehlerDifferential.D ℤ F))]
        rw [sumIdentity_677, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
      rw [hμ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [LinearMap.smul_apply]
      have e : (d a).liftKaehlerDifferential ω = Λ ω a := rfl
      rw [e, hω]; simp
    first
    | exact (Module.forall_dual_apply_eq_zero_iff F ω).1 hallImpl
    | exact (Module.forall_dual_apply_eq_zero_iff F).1 hallImpl
    | exact Module.eq_zero_of_forall_dual_eq_zero F hallImpl
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ hkerImpl
  let δ : Derivation ℤ F Ω := D.compAlgebraMap F
  refine ⟨fun a => δ.liftKaehlerDifferential (G (Pi.single a 1)), fun f => ?_⟩
  have e1 : D (φ f) = δ.liftKaehlerDifferential (KaehlerDifferential.D ℤ F f) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have e2 : KaehlerDifferential.D ℤ F f = G (Λ (KaehlerDifferential.D ℤ F f)) :=
    (LinearMap.congr_fun hG (KaehlerDifferential.D ℤ F f)).symm
  have e3Impl : (fun a => d a f) = ∑ a, d a f • (Pi.single a (1 : F) : Fin n → F) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, hΛ, e3Impl, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, Algebra.smul_def]
  exact mul_comm _ _

def matrixInProof_950 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons 1 v : Fin (n + 1) → Ω)
    (fun a => (Fin.cons 0 (fun b => y * P a b) : Fin (n + 1) → Ω)) : Fin (n + 1) → Fin (n + 1) → Ω)

def matrixInProof_793 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons q (fun _ => 0) : Fin (n + 1) → Ω)
    (fun a => (Fin.cons (w a) (fun b => if a = b then 1 else 0) : Fin (n + 1) → Ω)) :
      Fin (n + 1) → Fin (n + 1) → Ω)

def matrixInProof_938 {Ω : Type} [Field Ω] {n : ℕ} (u : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of fun i => (Fin.cons (u i) (c i) : Fin (n + 1) → Ω)

theorem matrixEqDet_33 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    (matrixInProof_950 y v P).det = y ^ n * P.det := by
  have h0 : ∀ i : Fin n, matrixInProof_950 y v P i.succ 0 = 0 := by intro i; simp [matrixInProof_950]
  have hs : (matrixInProof_950 y v P).submatrix (Fin.succAbove 0) Fin.succ = y • P := by
    ext a b; simp [matrixInProof_950, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_smul,
    Fintype.card_fin]
  simp [matrixInProof_950]

theorem matrixEqQ_2 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) : (matrixInProof_793 q w).det = q := by
  have h0 : ∀ j : Fin n, matrixInProof_793 q w 0 j.succ = 0 := by intro j; simp [matrixInProof_793]
  have hs : (matrixInProof_793 q w).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext a b; simp [matrixInProof_793, Fin.succAbove_zero, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_one]
  simp [matrixInProof_793]

theorem matrixIdentity_888 {Ω : Type} [Field Ω] {n : ℕ} (u u' : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω)
    (q : Ω) (w : Fin n → Ω) (hu : ∀ i, u' i = u i * q + ∑ a, c i a * w a) :
    matrixInProof_938 u' c = matrixInProof_938 u c * matrixInProof_793 q w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [matrixInProof_938, matrixInProof_793, hu]
  · simp [matrixInProof_938, matrixInProof_793]

theorem matrixIdentity_902 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Fin n → Derivation ℤ F F) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (c : Fin (n + 1) → Fin n → Ω) (hc : ∀ i f, D i (φ f) = ∑ a, c i a * φ (d a f))
    (Z : Fin (n + 1) → Ω) (s : Fin n → F) (hZImpl : ∀ b, Z b.succ = Z 0 * φ (s b)) :
    (Matrix.of fun i b => D i (Z b)) = matrixInProof_938 (fun i => D i (Z 0)) c *
      matrixInProof_950 (Z 0) (fun b => φ (s b)) ((Matrix.of fun a b => d a (s b)).map φ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [matrixInProof_938, matrixInProof_950]
  · simp only [matrixInProof_938, matrixInProof_950, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.map_apply]
    rw [hZImpl b, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x : Fin n, c i x * (Z 0 * φ (d x (s b))) = Z 0 * (c i x * φ (d x (s b))) :=
      fun x => by ring
    simp only [e]
    ring

theorem matrixIdentity_1335 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (Y Y' : Fin (n + 1) → Ω) (t t' : Fin n → F) (r : F)
    (ht : ∀ b, φ (t b) = Y b.succ / Y 0) (ht' : ∀ b, φ (t' b) = Y' b.succ / Y' 0)
    (hr : φ r = Y' 0 / Y 0) (h1 : (Matrix.of fun i b => D i (Y b)) = 1) :
    Y' 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det =
      Y 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t b)).det *
        (Matrix.of fun i b => D i (Y' b)).det := by
  have hY0Impl : Y 0 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h1 0) 0
    simp [h0] at e
  choose c hc using fun i => sumIdentity_598 φ d (D i)
  have key : ∀ (Z : Fin (n + 1) → Ω) (s : Fin n → F), Z 0 ≠ 0 → (∀ b, φ (s b) = Z b.succ / Z 0) →
      (Matrix.of fun i b => D i (Z b)).det =
        (matrixInProof_938 (fun i => D i (Z 0)) c).det * (Z 0 ^ n * φ (Matrix.of fun a b => d a (s b)).det) := by
    intro Z s hZ0 hs
    have hZImpl : ∀ b, Z b.succ = Z 0 * φ (s b) := by
      intro b; rw [hs b, mul_div_left_comm, div_self hZ0, mul_one]
    rw [matrixIdentity_902 φ d D c hc Z s hZImpl, Matrix.det_mul, matrixEqDet_33, RingHom.map_det]
    rfl
  have detLaw := key Y t hY0Impl ht
  rw [h1, Matrix.det_one] at detLaw
  by_cases hValueEqZero_65 : Y' 0 = 0
  · have hz : (Matrix.of fun i b => D i (Y' b)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [hValueEqZero_65])
    rw [hz, hValueEqZero_65]; simp
  · have hMulDivLeftCommIdentity : Y' 0 = Y 0 * φ r := by rw [hr, mul_div_left_comm, div_self hY0Impl, mul_one]
    have hKeyIdentity_11 := key Y' t' hValueEqZero_65 ht'
    have hGK : matrixInProof_938 (fun i => D i (Y' 0)) c =
        matrixInProof_938 (fun i => D i (Y 0)) c * matrixInProof_793 (φ r) (fun a => Y 0 * φ (d a r)) := by
      apply matrixIdentity_888
      intro i
      show D i (Y' 0) = D i (Y 0) * φ r +  ∑ a, c i a * (Y 0 * φ (d a r))
      rw [hMulDivLeftCommIdentity, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      have e : ∀ x : Fin n, c i x * (Y 0 * φ (d x r)) = Y 0 * (c i x * φ (d x r)) :=
        fun x => by ring
      simp only [e]; ring
    rw [hGK, Matrix.det_mul, matrixEqQ_2] at hKeyIdentity_11
    rw [hKeyIdentity_11, hMulDivLeftCommIdentity]
    linear_combination ((Y 0 * φ r) ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det) * detLaw

theorem fIdentity_49 (T : subgroupInProof) {f f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := by
  by_contra hNeInProof
  have h0 : f - f' ≠ 0 := sub_ne_zero.mpr hNeInProof
  have hl : LinearIndepOn AlgebraicNumbersImpl id ({f - f'} : Set T.R) := by
    first
    | exact LinearIndepOn.singleton h0
    | exact (linearIndepOn_singleton_iff AlgebraicNumbersImpl).mpr h0
  have hc := T.ind _ hl
  have hz : (fun x => T.ev x (f - f')) = 0 := by funext x; simp [map_sub, h x]
  exact LinearIndependent.ne_zero (⟨f - f', Set.mem_singleton _⟩ : ({f - f'} : Set T.R)) hc hz

theorem matrixInProof_928 (T : subgroupInProof) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R} (hP : PbImpl s g Φ) {j : ℕ} {f : T.R}
    (hf : T.matrixInProof_16 j f) : T.matrixInProof_16 j (Φ f) := by
  intro u x
  show T.ev (u • x) (Φ f) = u.1 ^ j * T.ev x (Φ f)
  rw [hP (u • x) f, hP x f, T.mvPolynomialNeAeval g u x, smul_smul, mul_comm s u, ← smul_smul]
  exact hf u (s • g • x)

theorem rangeMembership_40 (T : subgroupInProof) {j : ℕ} {p q : T.R} (hp : T.matrixInProof_16 j p) (hq : T.matrixInProof_16 j q) :
    T.ι p / T.ι q ∈ T.φ.range := (T.rangeIff _).2 ⟨j, p, q, hp, hq, rfl⟩

theorem isFractionRingRingEquivOfRingEquivEq_5 (T : subgroupInProof) (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := by
  first
  | exact IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f
  | simp [subgroupInProof.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem mapDivEq_2 (T : subgroupInProof) (Φ : T.R ≃+* T.R) (p q : T.R) :
    T.ext Φ (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := by
  rw [map_div₀, isFractionRingRingEquivOfRingEquivEq_5, isFractionRingRingEquivOfRingEquivEq_5]

theorem toRingEquivIdentity_4 (T : subgroupInProof) (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) (f : T.R) :
    T.ext Φ.toRingEquiv (T.ι f) = T.ι (Φ f) := isFractionRingRingEquivOfRingEquivEq_5 T _ f

theorem toRingEquivIdentity_2 (T : subgroupInProof) (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) (p q : T.R) :
    T.ext Φ.toRingEquiv (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := mapDivEq_2 T _ p q

theorem algebraMapIdentity_613 (T : subgroupInProof) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : AlgebraicNumbersImpl}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) {j : ℕ} {f : T.R}
    (hf : T.matrixInProof_16 j f) : Ψ f = algebraMap AlgebraicNumbersImpl T.R (a ^ j) * f := by
  apply fIdentity_49 T
  intro x
  rw [hΨ, map_mul (T.ev x), AlgHom.commutes, show T.ev (s • x) f = s.1 ^ j * T.ev x f from hf s x]
  simp [ha]

theorem yIdentity_61 (T : subgroupInProof) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : AlgebraicNumbersImpl}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) :
    ∀ y ∈ T.φ.range, T.ext Ψ y = y := by
  intro y hy
  obtain ⟨j, p, q, hp, hq, rfl⟩ := (T.rangeIff y).1 hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by rw [← ha]; rfl)
  have hNeInProof : T.ι (algebraMap AlgebraicNumbersImpl T.R (a ^ j)) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω),
      map_ne_zero_iff _ (algebraMap AlgebraicNumbersImpl T.R).injective]
    exact pow_ne_zero _ ha0
  rw [mapDivEq_2, algebraMapIdentity_613 T Ψ hΨ ha hp, algebraMapIdentity_613 T Ψ hΨ ha hq, map_mul T.ι, map_mul T.ι,
    mul_div_mul_left _ _ hNeInProof]

theorem toRingEquivEqDistBound (T : subgroupInProof) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R} {a : AlgebraicNumbersImpl} (hC : T.EvalIsCompactCondition)
    (hP : PbImpl s g Φ) (ha : a.1 = s.1) (t t'' : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t'' b) = T.ext Φ.toRingEquiv (T.φ (t b))) :
    T.ext Φ.toRingEquiv (T.integralIdentity t) = distBound_5 T a * T.integralIdentity t'' := by
  let Ψ : T.R ≃+* T.R := (T.ρ g).toRingEquiv.trans Φ.toRingEquiv
  have hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f := by
    intro x f
    show T.ev x (Φ (T.ρ g f)) = _
    rw [hP x (T.ρ g f), ← T.mvPolynomialNeAeval g s x, T.algebraicNumbersIdentity]
  have hinv : ∀ f, T.ρ g (T.ρ g⁻¹ f) = f := by
    intro f
    first
    | simp
    | (show (T.ρ g * T.ρ g⁻¹) f = f; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  have hcomp : ∀ ω, T.ext Φ.toRingEquiv ω = T.ext Ψ (T.ext (T.ρ g⁻¹).toRingEquiv ω) := by
    intro ω
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) ω
    rw [mapDivEq_2, mapDivEq_2, mapDivEq_2]
    show T.ι (Φ p) / T.ι (Φ q) = T.ι (Φ (T.ρ g (T.ρ g⁻¹ p))) / T.ι (Φ (T.ρ g (T.ρ g⁻¹ q)))
    rw [hinv, hinv]
  obtain ⟨-, hc2Impl, hc3⟩ := hC g⁻¹
  have hfix := yIdentity_61 T Ψ hΨ ha
  have hToRingEquivEqBy : ∀ b, T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (t b)) ∈ T.φ.range := by
    intro b
    obtain ⟨j, p, q, hp, hq, e⟩ := (T.rangeIff _).1 (RingHom.mem_range_self T.φ (t b))
    rw [e, mapDivEq_2]
    exact rangeMembership_40 T (hc2Impl j p hp) (hc2Impl j q hq)
  have hvol : T.integralIdentity t'' = T.ext (T.ρ g⁻¹).toRingEquiv (T.integralIdentity t) :=
    hc3 t t'' fun b => by rw [ht b, hcomp, hfix _ (hToRingEquivEqBy b)]
  rw [hcomp, ← hvol]
  simp only [subgroupInProof.integralIdentity]
  rw [map_mul (T.ext Ψ), isFractionRingRingEquivOfRingEquivEq_5, hfix _ (RingHom.mem_range_self T.φ _),
    algebraMapIdentity_613 T Ψ hΨ ha T.hNeInProof_2.2, pow_one, map_mul T.ι]
  exact mul_assoc _ _ _

theorem intermediateFieldAdjoin_2 : CharZeroMvPolynomialCondition_3 := by
  intro T m m' s g Φ s' g' Φ' a a' hC hP hP' ha ha' I I' D hD
  have hz : ∀ b, T.matrixInProof_16 1 (Φ (m.z (I b))) := fun b => matrixInProof_928 T hP (m.z1Impl _)
  have hz' : ∀ b, T.matrixInProof_16 1 (Φ' (m'.z (I' b))) := fun b => matrixInProof_928 T hP' (m'.z1Impl _)
  choose t ht using fun b : Fin T.n => RingHom.mem_range.1 (rangeMembership_40 T (m.z1Impl (I b.succ)) (m.z1Impl (I 0)))
  choose t' ht' using fun b : Fin T.n =>
    RingHom.mem_range.1 (rangeMembership_40 T (m'.z1Impl (I' b.succ)) (m'.z1Impl (I' 0)))
  choose u hu using fun b : Fin T.n => RingHom.mem_range.1 (rangeMembership_40 T (hz b.succ) (hz 0))
  choose u' hu' using fun b : Fin T.n => RingHom.mem_range.1 (rangeMembership_40 T (hz' b.succ) (hz' 0))
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (rangeMembership_40 T (hz' 0) (hz 0))
  have hJImpl : T.ι (Φ (m.J I)) = distBound_5 T a * (T.ι (Φ (m.z (I 0))) ^ (T.k * (T.n + 1)) * T.integralIdentity u) := by
    have e := congrArg (T.ext Φ.toRingEquiv) (m.jac I t ht)
    rw [toRingEquivIdentity_4, map_mul (T.ext Φ.toRingEquiv), map_pow (T.ext Φ.toRingEquiv), toRingEquivIdentity_4,
      toRingEquivEqDistBound T hC hP ha t u (fun b => by rw [hu b, ht b, toRingEquivIdentity_2])] at e
    rw [e]; ring
  have hJ' : T.ι (Φ' (m'.J I')) =
      distBound_5 T a' * (T.ι (Φ' (m'.z (I' 0))) ^ (T.k * (T.n + 1)) * T.integralIdentity u') := by
    have e := congrArg (T.ext Φ'.toRingEquiv) (m'.jac I' t' ht')
    rw [toRingEquivIdentity_4, map_mul (T.ext Φ'.toRingEquiv), map_pow (T.ext Φ'.toRingEquiv), toRingEquivIdentity_4,
      toRingEquivEqDistBound T hC hP' ha' t' u' (fun b => by rw [hu' b, ht' b, toRingEquivIdentity_2])] at e
    rw [e]; ring
  have core := matrixIdentity_1335 T.φ T.d D (fun b => T.ι (Φ (m.z (I b)))) (fun b => T.ι (Φ' (m'.z (I' b))))
    u u' r hu hu' hr hD
  beta_reduce at core
  have hk := congrArg (· ^ T.k) core
  simp only [mul_pow] at hk
  rw [hJImpl, hJ']
  simp only [subgroupInProof.integralIdentity, map_mul T.φ, map_pow T.φ]
  rw [pow_mul', pow_mul']
  linear_combination (distBound_5 T a * distBound_5 T a' * T.ι T.ν * T.φ ↑T.h) * hk

end PureShimura.IntegralExpansions
