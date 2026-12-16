import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.EvalNatCastAtLeastTwo
import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.SiegelSubdomainBounds.SiegelReductionTheory.PNoncommRing

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.SizeBounds
open PureShimura Matrix
open PureShimura.W (aevalIff_2 matrixInProof_6)
open PureShimura.InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition MatrixRankEvalDistinctSpanData CardSubMembershipCondition submonoidInProof_5 addSubgroupInProof_2 PlaceValuationIdentityCondition)
def valuationLePow {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def toLinearMapToAddMonoidHom {X : Prop} {P : ℕ → Prop} (_ : X → SiegelModularVarieties.PrimesPminLogPminData P) := P
def sizedSubring {X : Prop} {P : ℕ → ℕ → Prop} (_ : X → SiegelModularVarieties.PrimesPminLogPminData fun M => ∃ c, P M c) := P
instance instSized_2 (n : ℕ) : SizedImpl (LieLattice n) := ⟨fun L => (subringInProof_5 n).depGt (subringInProof_5 L.c)⟩
instance instSized : SizedImpl Dt := ⟨fun D => .subringLinearMap fun R => ContainsSpecialLinearImpl R ∧ MatrixDerivationCondition D.L R ∧ MvPolynomialMatrixCondition ℝ R D.y₀⟩
def Za {σ K : Type} [CommRing K] (x : σ → K) : EncArrTopEncData := ⟨fun R => ∀ i, IsAlgebraicSubringCondition R (x i), fun h l i =>
  let ⟨P, a, b, c, d⟩ := h i; ⟨P, a, b.trans l, fun j => (c j).trans (by exact_mod_cast l), d⟩⟩
def matrixLie (D : Dt) : EncArrTopEncData := .subringLinearMap fun R => ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.IntermediateFieldMatrixSubmoduleData D.L J E A ⊤),
  Lie.FiniteDimensionalStarCondition E ∧ P.FullImpl ∧ Aᵀ = A ∧ 2 ≤ r ∧ E ≤ IntermediateField.adjoin ℚ {z ∈ E | IsAlgebraicSubringCondition R z} ∧ ∀ i, (Za (P.e i)).p R ∧ (Za (P.f i)).p R
abbrev MvPolynomialAevalCondition_8 (D : Dt) : EncArrTopEncData := (subringInProof_5 D).depGt (matrixLie D)
abbrev ZcImpl (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) : EncArrTopEncData := (MvPolynomialAevalCondition_8 D).depGt ((Za y).depGt (subringInProof_5 t))
abbrev ZsImpl {n : ℕ} (H : Dt) (φ : Matrix (Fin n) (Fin H.n) ℚ) (c : MatrixMvPolynomialCondition n ℝ) : EncArrTopEncData := (subringInProof_5 H).depGt ((subringInProof_5 φ).depGt (Za c))
section
variable {D : Dt} {m k : ℕ} (ρ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ)
def mvPolynomialMatrix_9 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : FlipCondition m ℚ) : EncArrTopEncData := .subringLinearMap fun R => ∃ Ψ : FlipCondition m (MvPolynomial (Fin m × Fin m) ℚ),
  (∀ i j, matrixInProof_9 R (Ψ i j)) ∧ valuationLePow (fun h : submonoidInProof_5 ρ ψ a 0 φ e => h.ext) Ψ
abbrev subringDepGt (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : FlipCondition m ℚ) : EncArrTopEncData := (subringInProof_5 e).depGt (mvPolynomialMatrix_9 ρ ψ a φ e)
variable (y : MatrixMvPolynomialCondition D.n ℝ) (z : FlipCondition m ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (e : Fin 2 → FlipCondition m ℚ)
abbrev Zd : EncArrTopEncData := (ZcImpl D y t).depGt ((subringInProof_5 m).depGt ((subringInProof_5 ρ).depGt ((subringInProof_5 ψ).depGt ((subringInProof_5 a).depGt ((Za fun p : _ × _ => z p.1 p.2).depGt (subringInProof_5 e))))))
def CutOutInWeightDepGtCondition (Q : EncArrTopEncData → Prop) : Prop := CardSubMembershipCondition ρ ψ a y z t e ∧ Q (Zd ρ ψ a y z t e) ∧ ∀ i, ∃ H φ c y' t', MatrixRankEvalDistinctSpanData D (t i) H φ c ∧ InvariantKernel.CutOutInWeightImpl H y' t' ∧
  Q ((ZcImpl H y' t').depGt (ZsImpl H φ c)) ∧ ∀ j, ∃ H' φ' c' e', MatrixRankEvalDistinctSpanData H (t' j) H' φ' c' ∧ e' * e i = e' ∧ (∀ b ∈ CommuteIsHomogeneousCondition ρ a φ, b * matrixInProof_8 e' = matrixInProof_8 e' * b) ∧
    submonoidInProof_5 ρ ψ a (aevalIff_2 φ y' + c) (φ * φ') e' ∧ Q ((ZsImpl H' φ' c').depGt (subringDepGt ρ ψ a (φ * φ') e'))
end
def depGtAddSubgroup (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) : EncArrTopEncData := .subringLinearMap fun R => ∃ m ρ ψ a z e, CutOutInWeightDepGtCondition (m := m) ρ ψ a y z t e (·.p R)
abbrev AevalMatrixCondition (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) : EncArrTopEncData := (ZcImpl D y t).depGt (depGtAddSubgroup D y t)
def addSubgroupSized (D : Dt) : EncArrTopEncData := .subringLinearMap fun R => ∃ y t, addSubgroupInProof_2 D y t ∧ (AevalMatrixCondition D y t).p R
def sizedSubgroup {H : Dt} (s : FlipCondition H.n ℚ) : EncArrTopEncData := .subringLinearMap fun R => ∃ H' φ' c', MatrixRankEvalDistinctSpanData H s H' φ' c' ∧ (ZsImpl H' φ' c').p R
instance instSizedSubgroup {D : Dt} {t} : SizedImpl (FixedLocusForms.subgroupInProof D t) := ⟨fun W => .all fun i => ((ZcImpl (W.H i) (W.y i) (W.s i)).depGt (ZsImpl (W.H i) (W.φ i) (W.c i))).depGt
  (.all fun j => sizedSubgroup (W.s i j))⟩
variable [Sc] {S T U : EncArrTopEncData} {i j k : ℕ} {β : Type} {F : β → EncArrTopEncData} {P Q : β → Prop}
theorem comapEqValuation {X : (EncArrTopEncData → Prop) → Prop} (m : ∀ Q Q' : EncArrTopEncData → Prop, (∀ T, Q T → Q' T) → X Q → X Q') (o : X fun _ => True) :
    X (RelativeInequalityAt (.subringLinearMap fun R => X (·.p R)) · 0) := by
  classical
  by_cases h : ∃ R, X (·.p R)
  · exact m _ _ (fun T t => ⟨fun R ⟨r, l, x⟩ => T.mono t ((Nat.find_min' h x).trans l)⟩) (Nat.find_spec h)
  · exact m _ _ (fun T _ => ⟨fun R ⟨r, _, x⟩ => (h ⟨r, x⟩).elim⟩) o
theorem existsRelativeInequalityAt_6 {D y t} (h : addSubgroupInProof_2 D y t) : ∃ m ρ ψ a z e, CutOutInWeightDepGtCondition (m := m) ρ ψ a y z t e (RelativeInequalityAt (depGtAddSubgroup D y t) · 0) :=
  comapEqValuation (X := fun Q => ∃ m ρ ψ a z e, CutOutInWeightDepGtCondition (m := m) ρ ψ a y z t e Q) (fun _ _ q ⟨m, ρ, ψ, a, z, e, d, s, u⟩ => ⟨m, ρ, ψ, a, z, e, d, q _ s, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, h3, v⟩ := u i; ⟨H, φ, c, y', t', h1, h2, q _ h3, fun j =>
      let ⟨H', φ', c', e', g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := v j; ⟨H', φ', c', e', g1, g2, continuousLinearMapInProof, subgroupInProof_2, q _ decayLog⟩⟩⟩)
  (let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d, trivial, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1, h2, trivial, fun j => let ⟨H', φ', c', e', g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := v j; ⟨H', φ', c', e', g1, g2, continuousLinearMapInProof, subgroupInProof_2, trivial⟩⟩⟩)
theorem existsAddSubgroupRelativeInequality {D} (h : PlaceValuationIdentityCondition D) : ∃ y t, addSubgroupInProof_2 D y t ∧ RelativeInequalityAt (addSubgroupSized D) (AevalMatrixCondition D y t) 0 :=
  comapEqValuation (X := fun Q => ∃ y t, addSubgroupInProof_2 D y t ∧ Q (AevalMatrixCondition D y t)) (fun _ _ q ⟨y, t, a, b⟩ => ⟨y, t, a, q _ b⟩) (let ⟨y, t, a⟩ := h; ⟨y, t, a, trivial⟩)
theorem existsRelativeInequalityAtSized {H : Dt} {s} (h : ∃ H' φ' c', MatrixRankEvalDistinctSpanData H s H' φ' c') : ∃ H' φ' c', MatrixRankEvalDistinctSpanData H s H' φ' c' ∧ RelativeInequalityAt (sizedSubgroup s) (ZsImpl H' φ' c') 0 :=
  comapEqValuation (X := fun Q => ∃ H' φ' c', MatrixRankEvalDistinctSpanData H s H' φ' c' ∧ Q (ZsImpl H' φ' c')) (fun _ _ q ⟨x, y, t, a, b⟩ => ⟨x, y, t, a, q _ b⟩)
    (let ⟨x, y, t, a⟩ := h; ⟨x, y, t, a, trivial⟩)
theorem RelativeInequalityAt.submatrixIdentity (b : RelativeInequalityAt S (T.depGt U) i) : RelativeInequalityAt S T i := ⟨fun R s => (b.le R s).1⟩
theorem RelativeInequalityAt.r (b : RelativeInequalityAt S (T.depGt U) i) : RelativeInequalityAt S U i := ⟨fun R s => (b.le R s).2⟩
instance (priority := 90) Bd.zMemRange {V : EncArrTopEncData} [x : RelativeInequalityAt V (T.depGt U) i] {W : EncArrTopEncData} [z : subalgebraInProof (T.depGt U) W] [y : Bd S V j] : Bd S W (Nat.add i j) :=
  ⟨fun R s => W.mono (z.le _ (x.le _ (y.le R s))) (addIdentity_45 i j R).ge⟩
instance Bd.matrixIdentityToLieHom {D : Dt} [Bd S (subringInProof_5 D) i] : Bd S (subringInProof_5 D.L) i := .evalIdentity_31 (T := subringInProof_5 D) fun _ ⟨_, l, h⟩ =>
  ⟨h.2.1.1.trans l, fun a b c => le_trans (Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2.1.2 a b c)) l⟩
instance Bd.totalDegreeIffEval {D : Dt} [Bd S (subringInProof_5 D) i] : Bd S (subringInProof_5 D.n) i := .evalIdentity_31 (T := subringInProof_5 D.L) fun _ h => h.1
instance Bd.prodIdentity_3 {n : ℕ} {L : LieLattice n} [Bd S (subringInProof_5 L) i] : Bd S (subringInProof_5 L.c) i := .evalIdentity_31 (T := subringInProof_5 L) fun _ h => h.2
theorem RelativeInequalityAt.eq {α : Type} [SizedImpl α] {a b : α} (h : a = b) : RelativeInequalityAt (subringInProof_5 b) (subringInProof_5 a) 0 := ⟨fun _ e => h ▸ e⟩
instance (priority := 70) Bd.lam {α γ : Type} [SizedImpl γ] {f : α → γ} [x : ∀ z, Bd S (subringInProof_5 (f z)) i] : Bd S (subringInProof_5 (no_index f)) i := ⟨fun R s z => (x z).le R s⟩
instance Bd.all {α : Type} {f : α → EncArrTopEncData} [x : ∀ z, Bd S (f z) i] : Bd S (.all f) i := ⟨fun R s z => (x z).le R s⟩
instance Bd.instSubring_21 {n : ℕ} {s : Fin n} [Bd S (subringInProof_5 n) i] : Bd S (subringInProof_5 s.1) i := .evalIdentity_31 (T := subringInProof_5 n) fun _ h => s.2.le.trans h
instance Bd.cardLeAdd_2 {ι : Type} [Fintype ι] [x : Bd S (subringInProof_5 (Fintype.card ι + 1)) i] : Bd S (subringInProof_5 (Fintype.card (Option ι))) i :=
  .evalIdentity_31 (x := x) fun _ h => (Fintype.card_option (α := ι)).trans_le h
instance Bd.le1Impl {n a : ℕ} [Bd S (subringInProof_5 n) i] : Bd S (powLePowRightOneLeTwo fun c => n ≤ c + a) i := .evalIdentity_31 (T := subringInProof_5 n) fun _ h _ m => le_add_right (le_trans h m)
instance Bd.castMatrix_2 {a b : ℤ} [x : Bd S (subringInProof_5 (a.natAbs * b.natAbs)) i] : Bd S (subringInProof_5 (a * b)) i := .evalIdentity_31 (x := x) fun _ h => (Int.natAbs_mul a b).trans_le h
instance Bd.instSubringNoIndex {a : ℕ} [x : Bd S (subringInProof_5 a) i] : Bd S (subringInProof_5 (no_index (OfNat.ofNat a : ℤ))) i := x
theorem diagonalLePow (q : ℚ) : |q| ≤ q.num.natAbs := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
instance Bd.instSubring_13 {q : ℚ} [Bd S (subringInProof_5 q) i] : Bd S (subringInProof_5 ⌈q⌉₊) i := .evalIdentity_31 (T := subringInProof_5 q) fun _ h =>
  Nat.ceil_le.2 ((le_abs_self q).trans ((diagonalLePow q).trans (Nat.cast_le.2 h.1)))
instance Bd.matrixInProof_4 {q : ℚ} [Bd S (subringInProof_5 q) i] : Bd S (subringInProof_5 (q : ℝ)) i := .evalIdentity_31 (T := subringInProof_5 q) fun R h =>
  show |(q : ℝ)| ≤ R by exact_mod_cast (diagonalLePow q).trans (Nat.cast_le.2 h.1)
instance Bd.computableGtMul_2 {p q : ℚ} [Bd S (subringInProof_5 p) i] [Bd S (subringInProof_5 q) j] : Bd S (subringInProof_5 (p * q)) (Nat.add 1 (Nat.add i j)) := .valuationBound_25 (T := subringInProof_5 p) (U := subringInProof_5 q) fun R h h' =>
  ⟨le_trans (by rw [Rat.mul_num]; exact (Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_mul _ _).le) ((Nat.mul_le_mul h.1 h'.1).trans (finrankEqSubmodule R).2.1),
    (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)).trans ((Nat.mul_le_mul h.2 h'.2).trans (finrankEqSubmodule R).2.1)⟩
theorem isBoundedAtImInftyGtModularForm (c : ℕ → ℕ) (n : ℕ) : matrixInProof_7 (subringInProof_5 ((Finset.range (n + 1)).sup c)) 0 subringInProof_5 (· ∈ upperBounds (c '' Set.Iic n)) :=
  ⟨(Finset.range (n + 1)).sup c, by rintro _ ⟨m, l, rfl⟩; exact Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
theorem valuationBound_33 {P : ℕ → ℕ → Prop} (h : ∀ m, matrixInProof_7 (subringInProof_5 m) k subringInProof_5 (P m)) (n : ℕ) : matrixInProof_7 (subringInProof_5 n) k subringInProof_5 fun c₀ => ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c b hc using fun m => (h m).ex
  exact .intro ((Finset.range (n + 1)).sup c) (b := ⟨fun R s => Finset.sup_le fun m l => (b m).le R
    ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans s)⟩) fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩
theorem matrixInProof_7.sumMemMulCommMem (f : ∀ c, P c → Q c) (h : matrixInProof_7 S k F P) : ∃ c, Q c := h.toLexIdentity.imp f
theorem matrixInProof_7.le {b : ℕ} {P : ℕ → Prop} (h : ∃ c ≤ b, P c) : matrixInProof_7 (subringInProof_5 b) 0 subringInProof_5 P := let ⟨c, l, h⟩ := h; .intro c (b := .differentiableOnGtEval l) h
theorem containsSpecialLinear_13 (R : ℕ) : ContainsSpecialLinearImpl (ValuationSubringValuationCondition 2 R) := (Bd.mvPolynomialOfNat (S := .top) (a := 65536)).le R trivial
theorem powBoundInProof_5 (j R : ℕ) : A j R ≤ ValuationSubringValuationCondition j R := Monotone.iterate_le_of_le (ack_mono_right 6) Sc.le j R
theorem matrixInProof_7.factorialBound (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinearImpl R → S.p R → ∃ c, (F c).p (ValuationSubringValuationCondition j R) ∧ P c) : matrixInProof_7 S (Nat.add j 2) F P :=
  .subringLinearMap o fun R s => addIdentity_45 j 2 R ▸ h _ (containsSpecialLinear_13 R) (S.mono s (rBound_3 2 R))
theorem matrixInProof_7.langSilvermanConjectureArithmetic (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinearImpl R → S.p R → ∃ c, (F c).p (A j R) ∧ P c) : matrixInProof_7 S (Nat.add j 2) F P :=
  .factorialBound o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (powBoundInProof_5 j R), x.2⟩
theorem PbImpl.subringLinearMap {f : ℕ → ℕ} (h : ∃ c, ∀ X, 2 ≤ X → f X ≤ X ^ c) : PbImpl f := matrixSubring_4 h
theorem matrixGt_49 (x : ℝ) : matrixInProof_7 (subringInProof_5 x) 0 subringInProof_5 fun n : ℕ => x ≤ n := ⟨⌈x⌉₊, Nat.le_ceil x⟩
theorem matrixGt_66 (x : ℝ) : matrixInProof_7 (subringInProof_5 x) 9 subringInProof_5 fun n : ℕ => x < n := ⟨⌈x⌉₊ + 1, (Nat.le_ceil x).trans_lt (by simp)⟩
theorem matrixGtPow_3 (x : ℝ) : matrixInProof_7 (subringInProof_5 x) 0 subringInProof_5 fun n : ℕ => x < 2 ^ n := ⟨⌈x⌉₊, (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
def PrimesPminLogPminData (k : ℕ) (S : EncArrTopEncData) (P : ℕ → Prop) : Prop := matrixInProof_7 S k subringInProof_5 fun M₀ : ℕ => 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
theorem PrimesPminLogPminData.depGt {P Q : ℕ → Prop} (a : PrimesPminLogPminData i S P) (b : PrimesPminLogPminData j T Q) : PrimesPminLogPminData (Nat.add 1 (Nat.add i j)) (S.depGt T) fun M => P M ∧ Q M := by
  obtain ⟨x, u, x0, a⟩ := a.ex
  obtain ⟨y, v, y0Impl, b⟩ := b.ex
  have : Bd (S.depGt T) (subringInProof_5 x) i := ⟨fun R s => u.le R s.1⟩
  have : Bd (S.depGt T) (subringInProof_5 y) j := ⟨fun R s => v.le R s.2⟩
  exact .intro (x * y) (b := ⟨(Bd.mul (i := i) (j := j)).le⟩) ⟨Nat.mul_pos x0 y0Impl, fun M m d =>
    ⟨a M m ((Nat.dvd_mul_right x y).trans d), b M m ((Nat.dvd_mul_left y x).trans d)⟩⟩
def SubmoduleIsHomogeneousCondition : Prop := ∀ g, matrixInProof_7 (subringInProof_5 g) (mvPolynomialInProof_3 1) idealMvPolynomial_2 (valuationLePow fun h : SiegelModularVarieties.SubmoduleIsHomogeneousCondition => h g)
def SubringBaseCondition : Prop := ∀ g (c : ℝ), 0 < c → PrimesPminLogPminData (mvPolynomialInProof_3 1) ((subringInProof_5 g).depGt (idealMvPolynomial_2 c)) fun M => 4 ∣ M ∧ ∃ 𝒯, SiegelModularVarieties.Base g M c 𝒯
def FromBlocksUCondition : Prop := ∀ g, PrimesPminLogPminData (mvPolynomialInProof_3 1) (subringInProof_5 g) (toLinearMapToAddMonoidHom fun h : SiegelModularVarieties.FromBlocksUCondition => h g)
def EtaleCoordinatesIsOpenCondition : Prop := ∀ g, PrimesPminLogPminData (mvPolynomialInProof_3 1) (subringInProof_5 g) (toLinearMapToAddMonoidHom fun h : SiegelModularVarieties.EtaleCoordinatesIsOpenCondition => h g)
def AffineHeightInlIdentityCondition : Prop := ∀ g, PrimesPminLogPminData (mvPolynomialInProof_3 1) (subringInProof_5 g) fun M => matrixInProof_7 ((subringInProof_5 g).depGt (subringInProof_5 M)) (mvPolynomialInProof_3 1) subringInProof_5 (sizedSubring (fun h : SiegelModularVarieties.MumfordTateBounds.AffineHeightInlIdentityCondition => h g) M)
instance SubmoduleIsHomogeneousCondition.coe : Coe SubmoduleIsHomogeneousCondition SiegelModularVarieties.SubmoduleIsHomogeneousCondition := ⟨fun h g => (h g).toLexIdentity⟩
instance SubringBaseCondition.coe : Coe SubringBaseCondition SiegelModularVarieties.SubringBaseCondition := ⟨fun h g c p => (h g c p).toLexIdentity⟩
instance EtaleCoordinatesIsOpenCondition.coe : Coe EtaleCoordinatesIsOpenCondition SiegelModularVarieties.EtaleCoordinatesIsOpenCondition := ⟨fun h g => (h g).toLexIdentity⟩
end PureShimuraBounds.SizeBounds
