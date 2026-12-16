import P.SiegelModularVarieties.TangentSpaceHeights.PosLogRow
import P.SiegelModularVarieties.TangentSpaceHeights.IntermediateField
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

def mvPowerSeriesDegree {C A : Type} [Inv A] (ζ : A) (u p q : C → A) : Option (Fin 4 × C) → A :=
  fun o => o.elim ζ fun i => ![u, fun c => (u c)⁻¹, p, q] i.1 i.2
theorem finCasesExacts_2 {C A : Type} [Inv A] {ζ : A} {u p q : C → A} (P : A → Prop) (a : P ζ) (b : ∀ c, P (u c) ∧ P (u c)⁻¹)
    (c : ∀ c, P (p c)) (d : ∀ c, P (q c)) (i) : P (mvPowerSeriesDegree ζ u p q i) := by
  rcases i with _ | ⟨i, e⟩
  · exact a
  · fin_cases i
    exacts [(b e).1, (b e).2, c e, d e]
theorem finCasesExactsGt {C A B : Type} [Inv A] [Inv B] (f : A → B) (h : ∀ x, f x⁻¹ = (f x)⁻¹) (ζ : A) (u p q : C → A) :
    (fun i => f (mvPowerSeriesDegree ζ u p q i)) = mvPowerSeriesDegree (f ζ) (fun c => f (u c)) (fun c => f (p c)) fun c => f (q c) := by
  funext i
  rcases i with _ | ⟨i, e⟩
  · rfl
  · fin_cases i
    exacts [rfl, h _, rfl, rfl]

theorem submoduleAddSubmonoid.one' {k ν C : Type} [Field k] [Fintype C] [Nonempty C] {v : AbsoluteValue k ℝ} {ρ : ℕ} {row : ν → Fin ρ → k}
    {wt : ν → ℝ} {Q : Set ν} {b : ℝ} {r : Fin ρ → k} (h0 : 0 ≤ b) (h : ∃ j, j ∈ Q ∧ r = row j ∧ wt j ≤ b) :
    submoduleAddSubmonoid v row wt Q C b r := by
  obtain ⟨j, a, rfl, c⟩ := h
  exact submoduleAddSubmonoid.ackMembership (Classical.arbitrary C) a c h0

structure CardSubMembershipCondition (S : UltrafilterNumberFieldPosGermData) (O C X : Type) where
  k₀ : Subfield S.G
  x : O → C → dEqAdd S
  l : X → dEqAdd S
  e : X → O → ℤ
  c₀ : O → C
  ζ : dEqAdd S
  u : C → dEqAdd S
  A : O → C → C → dEqAdd S
  W : C → MvPolynomial (Option (Fin 4 × C)) ℚ
  supportLeLog : ℕ → ValuationSubring ℂ → Prop
  w : ℕ → ℝ
  Rel : ∀ m, O → (C → S.k m) → (C → C → S.k m) → Prop
namespace CardSubMembershipCondition
variable {S : UltrafilterNumberFieldPosGermData} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] (D : CardSubMembershipCondition S O C X)
abbrev PolynomialIdentityCondition := Derivation D.k₀ S.G S.G
def gen : (O × C) ⊕ X → S.G := Sum.elim (fun p => toFunInvFun_3 S (D.x p.1 p.2)) fun χ => toFunInvFun_3 S (D.l χ)
def K : IntermediateField D.k₀ S.G := IntermediateField.adjoin D.k₀ (Set.range D.gen)
def prodIdentity_3 (χ : X) (c : O → C) : dEqAdd S := D.l χ * ∏ o, D.x o (c o) ^ D.e χ o
def submoduleInProof (δ : D.PolynomialIdentityCondition) (o : O) (b : C) : S.G := ∑ c, toFunInvFun_3 S (D.A o b c) * δ (toFunInvFun_3 S (D.x o c))
def submoduleInProof_105 (δ : D.PolynomialIdentityCondition) (o : O) (c : C) : S.G :=
  aeval (mvPowerSeriesDegree (toFunInvFun_3 S D.ζ) (fun e => toFunInvFun_3 S (D.u e)) (D.submoduleInProof δ o) fun c' => toFunInvFun_3 S (D.x o c' / D.x o c)) (D.W c)
def matrixIdentity_10 (δ : D.PolynomialIdentityCondition) (a : dEqAdd S) : S.G := (toFunInvFun_3 S a)⁻¹ * δ (toFunInvFun_3 S a)
def adjugateEqDet (δ : D.PolynomialIdentityCondition) (χ : X) : S.G := δ (D.matrixIdentity_10 δ (D.l χ)) - ∑ o, D.e χ o * D.submoduleInProof_105 δ o (D.c₀ o)
structure SubringLamCondition : Prop where
  o : ↑D.k₀ = S.o
  alg : ∀ x, IsAlgebraic D.k₀ (toFunInvFun_3 S x) → toFunInvFun_3 S x ∈ D.k₀
  factorialBound : ∀ a ∈ D.K, a ∈ S.idealMvPowerSeries
  pos : ∃ j, D.gen j ∉ D.k₀
  one : ∀ o, D.x o (D.c₀ o) = 1
  nz : ∀ o c m m', D.x o c m ≠ 0 → D.x o c m' ≠ 0
  uniformPoints_10 : ∀ χ m, D.l χ m ≠ 0
  coeffEqSupport : toFunInvFun_3 S D.ζ ∈ D.k₀ ∧ ∀ c, toFunInvFun_3 S (D.u c) ∈ D.k₀
  wt : (∀ m, @submoduleInProof_3 (S.k m) (S.existsNumberFieldFinrank m) (D.supportLeLog m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0)
  j1Impl : ∃ 𝒟 : O → C → C → S.G, (∀ o c b, 𝒟 o c b ∈ D.K) ∧ ∀ (δ : D.PolynomialIdentityCondition) o c, δ (toFunInvFun_3 S (D.x o c)) = ∑ b, 𝒟 o c b * D.submoduleInProof δ o b
  j2Impl : ∀ δ : D.PolynomialIdentityCondition, (∀ o b, δ (D.submoduleInProof δ o b) = 0) → ∀ o c, D.x o c 0 ≠ 0 →
    δ (D.matrixIdentity_10 δ (D.x o c)) = D.submoduleInProof_105 δ o c - D.submoduleInProof_105 δ o (D.c₀ o)
  hSubmoduleIdentity : ∀ (δ : D.PolynomialIdentityCondition) o (ω : C → dEqAdd S) (d : C → C → dEqAdd S), (∀ b, toFunInvFun_3 S (ω b) = D.submoduleInProof δ o b) →
    (∀ c c', toFunInvFun_3 S (d c c') = δ (toFunInvFun_3 S (D.x o c' / D.x o c))) → ∀ᶠ m in (S.𝒰 : Filter ℕ), D.Rel m o (ω · m) fun c c' => d c c' m
  absoluteValueSubmodule : ∃ n : ℕ, ∀ m (v : AbsoluteValue (S.k m) ℝ) E o c, submoduleInProof_103 v E → v 2⁻¹ ≤ E → (∀ e, v (D.u e m) ≤ E ∧ v (D.u e m)⁻¹ ≤ E) →
    D.x o c m ≠ 0 → (∀ c', v (D.x o c' m / D.x o c m) ≤ 1) → ∃ A : C → C → S.k m, (∀ b c', v (A b c') ≤ E ^ n) ∧
      ∀ ω d, D.Rel m o ω d → ∀ b, ω b = ∑ c', A b c' * d c c'
  tor : ∀ m (v : AbsoluteValue (S.k m) ℝ) (c : O → C) χ (V : ValuationSubring ℂ),
    (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → (∀ p : S.k m, (p : ℂ) ∈ V ↔ v p ≤ 1) →
      ¬ D.supportLeLog m V → v (D.prodIdentity_3 χ c m) = 1
abbrev ArithmeticSubmoduleMatrixCarrier (O C X Φ : Type) := (O × C × C) ⊕ (X × (O → C)) ⊕ Φ
def evalEqZero_3 {Φ : Type} (φ : Φ → dEqAdd S) : ArithmeticSubmoduleMatrixCarrier O C X Φ → dEqAdd S :=
  Sum.elim (fun p => D.x p.1 p.2.2 / D.x p.1 p.2.1) (Sum.elim (fun p => D.prodIdentity_3 p.1 p.2) φ)
def AdImpl {Φ k : Type} [Field k] {ρ : ℕ} (v : AbsoluteValue k ℝ) (ω : Fin ρ → O → C → k) (ξ : ArithmeticSubmoduleMatrixCarrier O C X Φ → k)
    (d : Fin ρ → ArithmeticSubmoduleMatrixCarrier O C X Φ → k) (c : O → C) (r : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧
  ((∃ o e, r = fun i => ω i o e) ∨ (∃ χ, r = fun i => (ξ (.inr (.inl (χ, c))))⁻¹ * d i (.inr (.inl (χ, c)))) ∨
    ∃ f, r = (fun i => d i (.inr (.inr f))) ∧ max 1 (v (ξ (.inr (.inr f)))) ^ 2 ≤ b)
variable {D}
omit [Fintype O] [Fintype C] [Fintype X] in
theorem toSubringInProof (δ : D.PolynomialIdentityCondition) {a : S.G} (h : a ∈ D.k₀) : δ a = 0 := δ.map_algebraMap ⟨a, h⟩
omit [Fintype O] [Fintype C] [Fintype X] in
theorem rangeExp (δ : D.PolynomialIdentityCondition) (e : ℤ) (a : S.G) : δ (e * a) = e * δ a := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
omit [Fintype O] [Fintype C] [Fintype X] in
theorem algebraMapMembership_2 (q : ℚ) : algebraMap ℚ S.G q ∈ D.k₀ := by
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

theorem prodIdentityEqProd (χ : X) (c : O → C) : toFunInvFun_3 S (D.prodIdentity_3 χ c) = toFunInvFun_3 S (D.l χ) * ∏ o, toFunInvFun_3 S (D.x o (c o)) ^ D.e χ o := by
  simp only [prodIdentity_3, map_mul, map_prod, powIdentity_402]
theorem evalNeZero_2 (j) : D.gen j ∈ D.K := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
theorem degreeLTMembership {Φ : Type} {φ : Φ → dEqAdd S} (h : ∀ f, toFunInvFun_3 S (φ f) ∈ D.K) (j) : toFunInvFun_3 S (D.evalEqZero_3 φ j) ∈ D.K := by
  rcases j with ⟨o, c, c'⟩ | ⟨χ, c⟩ | f
  · exact (divEqMulInvMapMulEq _ _).symm ▸ div_mem (evalNeZero_2 (.inl (o, c'))) (evalNeZero_2 (.inl (o, c)))
  · exact (prodIdentityEqProd χ c).symm ▸ mul_mem (evalNeZero_2 (.inr χ)) (prod_mem fun o _ => zpow_mem (evalNeZero_2 (.inl (o, c o))) _)
  · exact h f
theorem SubringLamCondition.prodIdentityIdentity_6 (hD : D.SubringLamCondition) (χ : X) : D.prodIdentity_3 χ D.c₀ = D.l χ := by simp [prodIdentity_3, hD.one]
theorem SubringLamCondition.rep (hD : D.SubringLamCondition) {a : S.G} (h : a ∈ D.K) : ∃ z, toFunInvFun_3 S z = a :=
  let ⟨z, _, e, _⟩ := hD.factorialBound a h
  ⟨z, e.symm⟩
theorem SubringLamCondition.matrixIdentityIdentity_18 (hD : D.SubringLamCondition) (δ : D.PolynomialIdentityCondition) (χ : X) {c : O → C} (hc : ∀ o, D.x o (c o) 0 ≠ 0) :
    D.matrixIdentity_10 δ (D.prodIdentity_3 χ c) = D.matrixIdentity_10 δ (D.l χ) + ∑ o, D.e χ o * D.matrixIdentity_10 δ (D.x o (c o)) := by
  simp only [matrixIdentity_10, prodIdentityEqProd]
  exact coeffIdentity_2 δ _ _ _ (fun o => filterIff_11.2 (.of_forall fun m => hD.nz _ _ _ _ (hc o))) (filterIff_11.2 (.of_forall (hD.uniformPoints_10 χ)))
theorem SubringLamCondition.submoduleZModEqAlg (hD : D.SubringLamCondition) {ρ : ℕ} (δ : Fin ρ → D.PolynomialIdentityCondition) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Φ : Type} {φ : Φ → dEqAdd S}
    (h : ∀ f, toFunInvFun_3 S (φ f) ∈ D.K) : ∃ (d : Fin ρ → ArithmeticSubmoduleMatrixCarrier O C X Φ → dEqAdd S) (ω : Fin ρ → O → C → dEqAdd S),
      (∀ i j, toFunInvFun_3 S (d i j) = δ i (toFunInvFun_3 S (D.evalEqZero_3 φ j))) ∧ ∀ i o b, toFunInvFun_3 S (ω i o b) = D.submoduleInProof (δ i) o b := by
  choose d hd using fun i j => hD.rep (hK i _ (degreeLTMembership h j))
  choose z hz using fun i (p : O × C) => hD.rep (hK i _ (evalNeZero_2 (.inl p)))
  exact ⟨d, fun i o b => ∑ c, D.A o b c * z i (o, c), hd, fun i o b => by
    simp only [map_sum, map_mul, hz]; rfl⟩

theorem SubringLamCondition.use (hD : D.SubringLamCondition) [Nonempty C] (h0 : submoduleField) (tanInProof : SubfieldDerivationCondition) {ρ : ℕ} (htrImpl : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.PolynomialIdentityCondition) {Φ τ : Type} [Fintype Φ] [Fintype τ] {φ : Φ → dEqAdd S} (hφ : ∀ f, toFunInvFun_3 S (φ f) ∈ D.K)
    {d : Fin ρ → ArithmeticSubmoduleMatrixCarrier O C X Φ → dEqAdd S} {ω : Fin ρ → O → C → dEqAdd S} (hd : ∀ i j, toFunInvFun_3 S (d i j) = δ i (toFunInvFun_3 S (D.evalEqZero_3 φ j)))
    (hω : ∀ i o b, toFunInvFun_3 S (ω i o b) = D.submoduleInProof (δ i) o b) (t : τ → dEqAdd S) (ht : ∀ x, toFunInvFun_3 S (t x) ∈ D.k₀) (a n : ℕ) (ha : 0 < a)
    (y y' : dEqAdd S) (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (c : O → C) (E P : ℝ),
      (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → submoduleInProof_103 v E → (∀ x, v (t x m) ≤ E) →
      (∀ (r : Fin ρ → Fin ρ → S.k m) (b : Fin ρ → ℝ), (∀ j, AdImpl v (fun i o e => ω i o e m) (D.evalEqZero_3 φ · m) (fun i j => d i j m) c (r j) (b j)) →
        v (Matrix.of r).det ≤ P * ∏ j, b j) → v (y m) ≤ E ^ n * P ^ a ∧ v (y' m) ≤ E ^ n * P ^ a) :
    toFunInvFun_3 S y / toFunInvFun_3 S y' ∈ D.k₀ := by
  classical
  obtain ⟨n₀, h2⟩ := hD.absoluteValueSubmodule
  have eK : IntermediateField.adjoin D.k₀ (Set.range fun j => toFunInvFun_3 S (D.evalEqZero_3 φ j)) = D.K :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact degreeLTMembership hφ j))
      (IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨⟨o, c⟩ | χ, rfl⟩
        · exact ⟨.inl (o, D.c₀ o, c), congrArg (toFunInvFun_3 S) ((congrArg (D.x o c / ·) (hD.one o)).trans (div_one _))⟩
        · exact ⟨.inr (.inl (χ, D.c₀)), congrArg (toFunInvFun_3 S) (hD.prodIdentityIdentity_6 χ)⟩))
  refine keyElimMem h0 tanInProof D.k₀ hD.o a (n + (Fintype.card (Fin ρ → C) + n₀ * ρ) * a) ha (D.evalEqZero_3 φ) δ d
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)) D.supportLeLog D.w (fun j => hD.factorialBound _ (degreeLTMembership hφ j))
    (by rw [eK, htrImpl]) (fun i j => (hd i j).symm) hD.wt.1 hD.wt.2 (Sum.elim t (mvPowerSeriesDegree 2⁻¹ D.u D.u D.u)) (by
      rintro (x | x)
      · exact ht x
      · exact finCasesExacts_2 (fun z => toFunInvFun_3 S z ∈ D.k₀) (by rw [divEqMulInvMapMulEq_2, map_ofNat]; exact inv_mem (ofNat_mem _ 2))
          (fun c => ⟨hD.coeffEqSupport.2 c, inv_mem (hD.coeffEqSupport.2 c)⟩) hD.coeffEqSupport.2 hD.coeffEqSupport.2 x) y y' ?_
  have h1 := eventually_all.2 fun i => eventually_all.2 fun o =>
    hD.hSubmoduleIdentity (δ i) o (ω i o) (fun c c' => d i (.inl (o, c, c'))) (hω i o) fun c c' => hd i _
  filter_upwards [h, h1] with m h h1
  clear eK hd hω ht htrImpl
  refine ⟨h.1, fun v => ?_⟩
  choose c hc using fun o => Finite.exists_max fun c => v (D.x o c m)
  have hb : ∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1 := fun o => by
    have a1 : v 1 ≤ v (D.x o (c o) m) := (congrArg v (congrFun (hD.one o) m)).ge.trans (hc o _)
    rw [map_one] at a1
    exact ⟨v.pos_iff.1 (by linarith), fun c' => by rw [map_div₀]; exact div_le_one_of_le₀ (hc o c') (v.nonneg _)⟩
  refine ⟨{j | Sum.elim (fun p => p.2.1 = c p.1) (Sum.elim (fun p => p.2 = c) fun _ => True) j}, ?_,
    fun E R hE ht hR hM => ?_⟩
  · rintro (p | ⟨χ, c'⟩ | f) hj e
    · exact absurd e Bool.false_ne_true
    · obtain rfl : c' = c := hj
      refine ⟨?_, fun V => hD.tor m v _ χ V hb⟩
      change D.l χ m * (∏ o, D.x o (c' o) ^ D.e χ o) m ≠ 0
      rw [Finset.prod_apply]
      exact mul_ne_zero (hD.uniformPoints_10 χ m) (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (hb o).1)
    · exact absurd e Bool.false_ne_true
  have subalgebraInProof_4 : 1 ≤ E ^ n₀ := one_le_pow₀ hE.1
  have := h.2 v c E (E ^ (Fintype.card (Fin ρ → C) + n₀ * ρ) * R) hb hE (fun x => ht (.inl x)) fun r b hr => by
    have b1Impl : ∀ j, b j ≤ E ^ n₀ * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) subalgebraInProof_4
    have b0Impl : ∀ j, 0 ≤ E ^ n₀ * b j := fun j => (zero_le_one.trans (hr j).1).trans (b1Impl j)
    refine (matrixDet_18 (C := C) hE hR (fun j => (valuePos_27 _ _ _ _).le) hM b0Impl fun j => ?_).trans (le_of_eq ?_)
    · obtain ⟨a1, ⟨o, e, a2⟩ | ⟨χ, a2⟩ | ⟨f, a2, a3⟩⟩ := hr j
      · obtain ⟨A, a3, a4Impl⟩ := h2 m v E o (c o) hE (ht (.inr none))
          (fun e => ⟨ht (.inr (some (0, e))), ht (.inr (some (1, e)))⟩) (hb o).1 (hb o).2
        refine ⟨A e, fun c' => .inl (o, c o, c'), a2.trans (funext fun i => (a4Impl _ _ (h1 i o) e).trans ?_),
          fun c' => ⟨rfl, mul_le_mul (a3 e c') (le_trans ?_ a1) (valuePos_27 _ _ _ _).le (zero_le_one.trans subalgebraInProof_4)⟩⟩
        · rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) ((congrArg (· * _) inv_one).trans (one_mul _)).symm
        · exact le_of_eq ((congrArg (· ^ 2) (max_eq_left ((hb o).2 c'))).trans (one_pow 2))
      · exact submoduleAddSubmonoid.one' (b0Impl j) ⟨Sum.inr (Sum.inl (χ, c)), rfl, a2, a1.trans (b1Impl j)⟩
      · exact submoduleAddSubmonoid.one' (b0Impl j) ⟨Sum.inr (Sum.inr f), trivial,
          a2.trans (funext fun i => ((congrArg (· * _) inv_one).trans (one_mul _)).symm), a3.trans (b1Impl j)⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      ring
  rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
end CardSubMembershipCondition

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
