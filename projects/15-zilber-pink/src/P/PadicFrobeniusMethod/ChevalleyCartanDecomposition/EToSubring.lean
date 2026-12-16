import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubmoduleSystem
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Trans
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringSubtype

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.subringInProof_3
open Matrix PureShimura.L PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (StdIsUnitSepKaData)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
def subalgebraInProof (g : Matrix a b F) : Prop := ∀ i j, g i j ∈ O
def subalgebraInProof_9 (E E' : Matrix (Fin n) b F) : Prop := ∃ k k' : FlipCondition n F, subalgebraInProof O k ∧ subalgebraInProof O k' ∧ k' * k = 1 ∧ E' = k * E
variable {O} {E E' E'' : Matrix (Fin n) b F}
theorem subalgebraInProof.mul [Fintype b] {g : Matrix a b F} {h : Matrix b c F} (u : subalgebraInProof O g) (v : subalgebraInProof O h) : subalgebraInProof O (g * h) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (u i k) (v k j)
theorem subalgebraInProof.add {g h : Matrix a b F} (u : subalgebraInProof O g) (v : subalgebraInProof O h) : subalgebraInProof O (g + h) := fun i j => add_mem (u i j) (v i j)
theorem subalgebraInProof.intermediateFieldGt {g h : Matrix a b F} (u : subalgebraInProof O g) (v : subalgebraInProof O h) : subalgebraInProof O (g - h) := fun i j => sub_mem (u i j) (v i j)
theorem subalgebraInProof.smul {g : Matrix a b F} (u : subalgebraInProof O g) {x : F} (h : x ∈ O) : subalgebraInProof O (x • g) := fun i j => mul_mem h (u i j)
theorem subalgebraDiagonal {d : Fin n → F} (h : ∀ i, d i ∈ O) : subalgebraInProof O (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_mem _]
theorem submoduleEqElim : subalgebraInProof O (1 : FlipCondition n F) := subalgebraDiagonal fun _ => one_mem _
theorem subalgebraInProof_9.reflImpl : subalgebraInProof_9 O E E := ⟨1, 1, submoduleEqElim, submoduleEqElim, one_mul _, (Matrix.one_mul _).symm⟩
theorem subalgebraInProof_9.symm : subalgebraInProof_9 O E E' → subalgebraInProof_9 O E' E := fun ⟨k, k', u, v, e, r⟩ =>
  ⟨k', k, v, u, mul_eq_one_comm.1 e, by rw [r, ← Matrix.mul_assoc, e, Matrix.one_mul]⟩
theorem subalgebraInProof_9.trans : subalgebraInProof_9 O E E' → subalgebraInProof_9 O E' E'' → subalgebraInProof_9 O E E'' := fun ⟨k, k', u, v, e, r⟩ ⟨h, h', u', v', e', r'⟩ =>
  ⟨h * k, k' * h', u'.mul u, v.mul v', by rw [mul_assoc, ← mul_assoc h', e', one_mul, e], by rw [r', r, Matrix.mul_assoc]⟩
theorem subalgebraInProof_9.mul [Fintype b] (h : subalgebraInProof_9 O E E') (g : Matrix b c F) : subalgebraInProof_9 O (E * g) (E' * g) :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_assoc]⟩
theorem subalgebraInProof_9.smul (h : subalgebraInProof_9 O E E') (x : F) : subalgebraInProof_9 O (x • E) (x • E') :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_smul]⟩
theorem subalgebraInProof_9.overEqLift {x : F} (z : x ≠ 0) (h : subalgebraInProof_9 O (x • E) (x • E')) : subalgebraInProof_9 O E E' := by
  simpa only [inv_smul_smul₀ z] using h.smul x⁻¹
theorem subalgebraInProof_71 {W : Type} [CommRing W] {f : W →+* F} (h : ∀ w, f w ∈ O) {k : FlipCondition n W} (u : IsUnit k) : subalgebraInProof_9 O E (k.map f * E) :=
  let ⟨k', e⟩ := u.exists_left_inv
  ⟨k.map f, k'.map f, fun _ _ => h _, fun _ _ => h _, by rw [← Matrix.map_mul, e]; exact map_one f.mapMatrix, rfl⟩

variable {A A' g g' : FlipCondition n F}
theorem proj (e : A' * A = 1) {x : Fin n → F} (hx : ∀ i, x i ∈ O) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ i j, S i → ¬ S j → ∃ c ∈ O, c * (x j - x i) = 1) (u : subalgebraInProof O (A * diagonal x * A')) :
    subalgebraInProof O (A * diagonal (fun i => if S i then 1 else 0) * A') := by
  have k : ∀ c ∈ O, subalgebraInProof O (A * diagonal (fun _ => c) * A') := fun c m => by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.1 e]; exact submoduleEqElim.smul m
  let C : Subsemiring (Fin n → F) :=
    { carrier := {d | subalgebraInProof O (A * diagonal d * A')}
      mul_mem' := fun u v => by
        have := subalgebraInProof.mul u v
        rwa [mul_assoc, ← mul_assoc A', ← mul_assoc A', e, one_mul, ← mul_assoc, mul_assoc A, diagonal_mul_diagonal] at this
      one_mem' := k 1 (one_mem _)
      add_mem' := fun u v => by have := subalgebraInProof.add u v; rwa [← add_mul, ← mul_add, diagonal_add] at this
      zero_mem' := k 0 (zero_mem _) }
  let y : Fin n → C := fun i => ⟨x, u⟩ + ⟨_, k _ (neg_mem (hx i))⟩
  obtain ⟨r, s, t⟩ : IsCoprime (∏ i with S i, y i) (∏ j with ¬ S j, y j) :=
    .prod_left fun i hi => .prod_right fun j hj => by
      obtain ⟨c, m, q⟩ := h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      exact ⟨⟨_, k c m⟩, ⟨_, k _ (neg_mem m)⟩, Subtype.ext (funext fun z => by
        show c * (x z + -x i) + -c * (x z + -x j) = 1
        linear_combination q)⟩
  have z : ∀ (T : Finset _) i, i ∈ T → (∏ j ∈ T, y j).1 i = 0 := fun T i m => by
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero m (add_neg_cancel _)
  have w : (fun i => if S i then 1 else 0) = (s * ∏ j with ¬ S j, y j).1 := funext fun i => by
    have q : r.1 i * (∏ i with S i, y i).1 i + s.1 i * (∏ j with ¬ S j, y j).1 i = 1 := congrFun (congrArg Subtype.val t) i
    show _ = s.1 i * (∏ j with ¬ S j, y j).1 i
    split_ifs with d
    · rwa [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero, zero_add, eq_comm] at q
    · rw [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero]
  exact w ▸ (s * ∏ j with ¬ S j, y j).2

variable {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ}
variable (H μ F) in
def diagonalFMembership (w : ℤ) : FlipCondition n F := diagonal fun i => if H.wt i ⬝ᵥ μ = w then 1 else 0
theorem fMembership_18 (γ : TwoFamGenSymData H O.toSubring) (h : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (u : subalgebraInProof O g) : subalgebraInProof O g' := by
  obtain ⟨κ, k⟩ := ((isUnit_iff_isUnit_det _).2 γ.isKillingDistinct).exists_left_inv
  have k' : κ.map O.toSubring.subtype * isKillingDistinct H.L F = 1 := by
    rw [← PadicFrobenius.FrobeniusMatrices.mapMatrixIdentity_6 O.toSubring.subtype, ← Matrix.map_mul, k]; exact map_one O.toSubring.subtype.mapMatrix
  rw [← one_mul g', ← k', ← h.isKillingDistinct e, mul_assoc, mul_assoc, e, mul_one]
  exact subalgebraInProof.mul (fun i j => (κ i j).2) (subalgebraInProof.mul (fun i j => u j i) fun i j => intCast_mem O _)
theorem matrixMembership (γ : StdIsUnitSepKaData H O.toSubring) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : MvPolynomialIsHomogeneousCondition H.L A) (e : A * A' = 1) (hk : g' ∈ G H ⊤ ⊤) (ia : subalgebraInProof O g)
    (e1 : A = g * g') (h1 : subalgebraInProof O (A * diagonalFMembership F H μ 1 * A')) (h2 : subalgebraInProof O (A * diagonalFMembership F H (-μ) 1 * A')) :
    ∃ m m', MvPolynomialIsHomogeneousCondition H.L m' ∧ m' * m = 1 ∧ m' ∈ submoduleInProof_7 H F (evalGt ⊤ μ) ∧ subalgebraInProof O (A * m) ∧ subalgebraInProof O (m' * A') := by
  have δ := (γ.map O.toSubring.subtype).toTwoFamGenSymData
  have hP : ∀ j, subalgebraInProof O (A * diagonalFMembership F H μ (H.wt j ⬝ᵥ μ) * A') := fun j => by
    have := abs_le.1 (w j)
    obtain q | q | q : H.wt j ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ = -1 ∨ H.wt j ⬝ᵥ μ = 0 := by omega
    · rwa [q]
    · simpa only [q, diagonalFMembership, dotProduct_neg, neg_eq_iff_eq_neg] using h2
    · have := (submoduleEqElim.intermediateFieldGt h1).intermediateFieldGt h2
      rw [← e, ← sub_mul, ← sub_mul, ← mul_one_sub, ← mul_sub, diagonalFMembership, diagonalFMembership, ← diagonal_one, diagonal_sub, diagonal_sub] at this
      convert this using 3
      refine congrArg diagonal (funext fun i => ?_)
      have := abs_le.1 (w i)
      rw [q, dotProduct_neg]
      split_ifs <;> first | omega | simp
  obtain ⟨ρ, tendstoGtAtTop, r1, -⟩ := γ.hasFDerivAtIdentity.refine μ
  obtain ⟨k', hk', kkImpl, -⟩ := δ.mulEqOne hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := γ.matrixEqSubmodule (μ := ρ) (fun i a _ => tendstoGtAtTop i a) hk'
  have z : ∀ v ∈ evalGt ⊤ μ, v ∈ (⊤ : LtImpl l) ∧ v ⬝ᵥ μ = 0 := fun v => Decompositions.subalgebraIff.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.mvPolynomialEqMul_6 z (mul_mem (δ.mvPolynomialLeSubmonoid z (fun v a b => Decompositions.subalgebraIff.2 ⟨a, b⟩) r1 hu) (δ.gMemSubmonoid z (gMembership ht)))
  obtain ⟨k₁, hk₁, k1Impl, -⟩ := δ.mulEqOne hk₀
  obtain ⟨m', hm', m1, prodEqMul⟩ := δ.mulEqOne hm
  have b : subalgebraInProof O (A * (m * N)) := by
    rw [← e2, e1, mul_assoc, ← mul_one (u * t), ← k1Impl, ← mul_assoc (u * t), ← mul_assoc g', kkImpl, one_mul]
    exact ia.mul (aMembership_3 γ.two hk₁)
  have c1 : ∀ s, diagonalFMembership F H μ s * m = m * diagonalFMembership F H μ s := fun s => Matrix.ext fun i j => by
    rw [diagonalFMembership, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt i - H.wt j ∈ evalGt ⊤ μ
    · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (z _ c).2)]
    · rw [Decompositions.gMemSubmodule hm i j c, zero_mul, zero_mul]
  have i1Impl : subalgebraInProof O (A * m) := fun i j => by
    have := (hP j).mul b i j
    rw [mul_assoc, ← mul_assoc A', mul_eq_one_comm.1 e, one_mul, mul_assoc, ← mul_assoc _ m, c1, mul_assoc, ← mul_assoc,
      Matrix.mul_apply] at this
    rw [← mul_one (A * m), Matrix.mul_apply]
    convert this using 3 with s
    rw [diagonalFMembership, diagonal_mul]
    split_ifs with c
    · rw [one_mul, eq_comm, ← sub_eq_zero]
      exact (δ.lamIff.1 hN).2 s j fun q => by have := q.2; rw [sub_dotProduct, c] at this; omega
    · rw [zero_mul]
      exact one_apply_ne fun q => c (q ▸ rfl)
  exact ⟨m, m', (δ.submoduleBound_2 hm').1, prodEqMul, Decompositions.gMemSubmodule hm', i1Impl, fMembership_18 γ.toTwoFamGenSymData (h.mul (δ.submoduleBound_2 hm).1) (Decompositions.mulEqOne_6 e m1) i1Impl⟩
def subgroupZModInl : Prop := PadicFrobenius.CharZeroLieRingCondition fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → TwoFamGenSymData H O.toSubring ∧ ∀ A A' : FlipCondition n F, MvPolynomialIsHomogeneousCondition H.L A → A * A' = 1 →
    subalgebraInProof O (A * diagonalFMembership F H μ 1 * A') → subalgebraInProof O (A * diagonalFMembership F H (-μ) 1 * A') →
    ∃ m m', MvPolynomialIsHomogeneousCondition H.L m' ∧ m' * m = 1 ∧ m' ∈ submoduleInProof_7 H F (evalGt ⊤ μ) ∧ subalgebraInProof O (A * m) ∧ subalgebraInProof O (m' * A')
theorem matrixValuationSubring : subgroupZModInl := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := comapIdentityConnectedComponentIn n l H σ
  obtain ⟨c', h'⟩ := Decompositions.existsIsUnitFactorial_3 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := Decompositions.mulEqOne_25 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toTwoFamGenSymData, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact matrixMembership γ w a e (valuationIdentityIdentity_5 (γ.map O.toSubring.subtype).two ▸ hk) (subalgebraInProof.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
theorem aevalSubEqZero {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (singleMembership : Function.Injective f) {M : FlipCondition n R}
    (h : MvPolynomialIsHomogeneousCondition H.L (f.mapMatrix M)) : MvPolynomialIsHomogeneousCondition H.L M :=
  aevalInProof_4 fun i => sub_eq_zero.1 (Matrix.map_injective singleMembership (show f.mapMatrix _ = f.mapMatrix _ by rw [mapMatrixIdentity_14, h, sub_self, map_zero]))

end PureShimura.PadicEtaleCharts.subringInProof_3
