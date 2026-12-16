import P.PadicFrobeniusMethod.LocalFrobeniusData.SubmoduleSystem
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.YA
import P.IntegralShimuraModels.IntegralAffineCharts.FiniteTypeAlgebraMapMulDef

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.MatrixDetCondition
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A Dt MvPolynomial
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank DisjointRenamingCondition submoduleInProof_49 MvPolynomialSubringCondition)

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L M N d k : ℕ} {a a' : MvPolynomialTotalDegreeCondition e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (FlipCondition D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : FlipCondition e.s.N B}
  {α : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {E E' : subringInProof_4 e} {κ : FlipCondition D.n (expAevalIdentity p)}
theorem valuationBound_7 {K : Type} [Field K] [CharZero K] (k : ℕ) : (p : K) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)
theorem logDiscrNonneg (h : M.Coprime p) : 0 < 3 * M := Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using h))
theorem isUnitIdentity {ξ} {Γ : FlipCondition e.s.N ℂ} (o : a'.subringInProof_3 ξ y E') (h : DenEqvCondition D D d α) (u : (p : ℂ) ^ k • (E' * idealEqFinrank α) = Γ * E) : IsUnit Γ.det := by
  refine (isUnit_iff_isUnit_det _).1 (vecMul_injective_iff_isUnit.1 fun v w r => ?_)
  by_cases n : Nonempty (Fin e.s.N)
  · have t : ∀ v : MatrixMvPolynomialCondition e.s.N ℂ, (of (fun _ => (p : ℂ) ^ k • v) : FlipCondition e.s.N ℂ) * E' = of (fun _ => v ᵥ* Γ) * E * idealEqFinrank α⁻¹ := fun v => by
      show ((p : ℂ) ^ k • (of (fun _ => v) : FlipCondition e.s.N ℂ)) * E' = _
      rw [show (of fun _ => v ᵥ* Γ : FlipCondition e.s.N ℂ) = of (fun _ => v) * Γ from rfl, Matrix.mul_assoc _ Γ, ← u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, mulEqOne_7 h, Matrix.mul_one]
    have := t v
    rw [show v ᵥ* Γ = w ᵥ* Γ from r, ← t w] at this
    exact smul_right_injective _ (valuationBound_7 (K := ℂ) (p := p) k) (congrFun (gIdentity o this) n.some)
  · exact funext fun i => (n ⟨i⟩).elim
variable (𝓗 k) in
def KInProof (j : e.W →+* P) (u : a.R → P) (u' : a'.R → P) (G Γ : FlipCondition e.s.N P) (χ : P →+* e.w.V) : Prop := χ.comp j = e.ι ∧
  ∃ α ∈ 𝓗, ∃ (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V), ∃ y E E' c', ⇑x = χ ∘ u ∧ ⇑x' = χ ∘ u' ∧ a.subringInProof_3 x y E ∧ a'.subringInProof_3 x' (algebraicIndependentEqZero α y) E' ∧ (p : ℂ) ^ k • (E' * idealEqFinrank α) = c' * E ∧
    c' * (G.map χ).map e.w.V.subtype = (Γ.map χ).map e.w.V.subtype
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : FlipCondition e.s.N P} (T : submoduleInProof_49 a a' 𝓗 B ι ι' ω ζ k c)
include T
theorem mulIdentity_968 [Field K] [IsAlgClosed K] (χ : P →+* K) (h : ∀ f, (∀ ev, KInProof k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    ∃ w, ∃ z : B →+* K, e.ι w = ζ ∧ z ω = χ (j w) ∧ (∀ r, z (ι r) = χ (u r)) ∧ (∀ r, z (ι' r) = χ (u' r)) ∧ c.map z * G.map χ = Γ.map χ := by
  obtain ⟨fin, q, isAdicCompleteIdeal, -, hq⟩ := T.fin
  let w : e.W := ⟨⟨ζ.1, (e.hK.2 _).2 fun ε l => ⟨_, Subfield.subset_closure ⟨q, isAdicCompleteIdeal, congrArg Subtype.val hq⟩, by simpa using l⟩⟩, ζ.2⟩
  have : ∀ t : {ev // KInProof k 𝓗 j u u' G Γ ev}, ∃ z : B →+* e.w.V, z ω = t.1 (j w) ∧ (∀ r, z (ι r) = t.1 (u r)) ∧
      (∀ r, z (ι' r) = t.1 (u' r)) ∧ c.map z * G.map t.1 = Γ.map t.1 := by
    rintro ⟨t, h0, α, m, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩
    obtain ⟨z, z0, rfl, rfl, rfl⟩ := (T.pts x x' c').2 ⟨α, m, y, E, E', o, o', h3⟩
    exact ⟨z, z0.trans (RingHom.congr_fun h0 w).symm, congrFun h1, congrFun h2,
      Matrix.map_injective e.w.V.subtype_injective ((Matrix.map_mul (f := e.w.V.subtype)).trans h4)⟩
  choose z h0 h1 h2 h3 using this
  obtain ⟨Z, hZImpl⟩ := lo fin Subtype.val z χ (fun f k => h f fun t m => k ⟨t, m⟩) (sup_le
    (fun _ ⟨r, k⟩ => ⟨u r, k ▸ funext fun t => (h1 t r).symm⟩) fun _ ⟨r, k⟩ => ⟨u' r, k ▸ funext fun t => (h2 t r).symm⟩)
  have o : ∀ b f, (∀ t, z t b = t.1 f) → Z b = χ f := fun b f k => by simpa using hZImpl Unit (fun _ => b) 1 f (by simpa using k)
  exact ⟨w, Z, rfl, o _ _ h0, fun r => o _ _ (h1 · r), fun r => o _ _ (h2 · r),
    Matrix.ext fun i l => hZImpl _ (c i) (G · l) (Γ i l) fun t => congrFun₂ (h3 t) i l⟩
theorem mulIdentitySubtype (χ : P →+* e.w.V) (hj : χ.comp j = e.ι) (h : ∀ f, (∀ ev, KInProof k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    KInProof k 𝓗 j u u' G Γ χ := by
  obtain ⟨w, z, rfl, h0, h1, h2, h3⟩ := mulIdentity_968 T (e.w.V.subtype.comp χ) fun f k => congrArg Subtype.val (h f k)
  have l : ι.range ⊔ ι'.range ≤ e.w.V.toSubring.comap z := sup_le (fun _ ⟨r, k⟩ => k ▸ show z (ι r) ∈ e.w.V from h1 r ▸ (χ _).2)
    fun _ ⟨r, k⟩ => k ▸ show z (ι' r) ∈ e.w.V from h2 r ▸ (χ _).2
  have i : ∀ b, z b ∈ e.w.V := fun b => monicEqZero_2 _ (bMemO T.fin.1 z _ (fun _ h => l h) b)
  obtain ⟨α, m, y, E, E', o, o', k⟩ := (T.pts _ _ _).1 ⟨z.codRestrict _ i,
    Subtype.ext (h0.trans (congrArg Subtype.val (RingHom.congr_fun hj w))), rfl, rfl, rfl⟩
  exact ⟨hj, α, m, _, _, y, E, E', _, funext fun r => Subtype.ext (h1 r), funext fun r => Subtype.ext (h2 r), o, o', k, h3⟩
end
def evalElim (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : FlipCondition e.s.N P) : PadicFrobenius.ValuationSubmonoidCondition e a a' →+* P :=
  eval₂Hom j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2))
variable (a a') in
def inrEvalElim : FlipCondition e.s.N (PadicFrobenius.ValuationSubmonoidCondition e a a') := of fun i l => .X (.inr (.inr (i, l)))
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : FlipCondition e.s.N P)
theorem evalElimEqJ : (evalElim j x x' Γ).comp C = j := RingHom.ext fun _ => eval₂Hom_C _ _ _
theorem evalElimIdentity_2 (r) : evalElim j x x' Γ (.X (.inl r)) = x r := eval₂Hom_X' _ _ _
theorem evalElimIdentity (r) : evalElim j x x' Γ (.X (.inr (.inl r))) = x' r := eval₂Hom_X' _ _ _
theorem evalElimIdentity_3 : (inrEvalElim a a').map (evalElim j x x' Γ) = Γ := Matrix.ext fun _ _ => eval₂Hom_X' _ _ _
end
theorem aevalEquivEqMinpoly {n m : Type} (f : P →+* B) (g : Matrix n m P) : ((p : P) ^ k • g).map f = (p : B) ^ k • g.map f := Matrix.ext fun _ _ => by simp
theorem matrixEqOne_4 {n : ℕ} (f : P →+* B) : (1 : FlipCondition n P).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem powIdentity_180 {Γ : FlipCondition e.s.N ℂ} (u : (p : ℂ) ^ N • E' = Γ * E) : ∃ c', (p : ℂ) ^ k • E' = c' * E ∧ (p : ℂ) ^ N • c' = (p : ℂ) ^ k • Γ :=
  ⟨((p : ℂ) ^ k / p ^ N) • Γ, by rw [Matrix.smul_mul, ← u, smul_smul, div_mul_cancel₀ _ (valuationBound_7 N)], by
    rw [smul_smul, mul_div_cancel₀ _ (valuationBound_7 N)]⟩
theorem idealInclusion {α₀ o} (l : 0 < L) (h : SubfieldCoprimeCondition L (matrixInProof_10 p α₀) κ) : α ∈ MvPolynomialSubringCondition e.w D L N o α₀ ↔ DenEqvCondition D D (p ^ N) α ∧ SubfieldCoprimeCondition L (matrixInProof_10 p α) κ ∧ (o → DisjointRenamingCondition e.w D α) :=
  and_congr_right' (and_congr_left' ⟨fun u => expSym_2 (matrixInProof_124 mvPolynomialIsHomogeneous u) h, fun u => eqvInProof_5 l (expSym_2 u (isSymmInProof h))⟩)
variable {a a' : MvPolynomialTotalDegreeCondition e (3 * M)} (countableMvPolynomial : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include countableMvPolynomial m m'
theorem sMemEval (o : Prop) [CommRing K] [Nontrivial K] (χ : PadicFrobenius.ValuationSubmonoidCondition e a a' →+* K) (h : ∀ f, (∀ α y ζ ζ' Γ', (o → DisjointRenamingCondition e.w D α) →
    ConstVarSaturationData e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → χ f = 0) : ∃ α₀, SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p α₀) κ ∧ ∃ (B : Type) (_ : CommRing B),
    ∃ ι ι' ω ζ k c, submoduleInProof_49 a a' (MvPolynomialSubringCondition e.w D (3 * M) (2 * N) o α₀) B ι ι' ω ζ k c ∧ ∀ f, (∀ ev, KInProof k (MvPolynomialSubringCondition e.w D (3 * M) (2 * N) o α₀) C
      (fun r => .X (.inl r)) (fun r => .X (.inr (.inl r))) ((p : PadicFrobenius.ValuationSubmonoidCondition e a a') ^ (2 * N) • 1) ((p : PadicFrobenius.ValuationSubmonoidCondition e a a') ^ k • inrEvalElim a a') ev →
        ev f = 0) → χ f = 0 := by
  obtain ⟨α₀, g⟩ : ∃ α₀, SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p α₀) κ := by_contra fun n =>
    one_ne_zero (χ.map_one.symm.trans (h 1 fun α _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim))
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.matrixInProof_50.tg M countableMvPolynomial a m a' m' (2 * N) o α₀
  refine ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, fun f u => h f fun α y x x' Γ v ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := powIdentity_180 (k := k) t
  refine u (evalElim e.ι x x' Γ) ⟨evalElimEqJ .., α, (idealInclusion (logDiscrNonneg countableMvPolynomial) g).2 ⟨t1, t2, v⟩, x, x', y, E, E', c', funext fun r => (evalElimIdentity_2 ..).symm,
    funext fun r => (evalElimIdentity ..).symm, o, o', c1, ?_⟩
  rw [aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, matrixEqOne_4, matrixEqOne_4, evalElimIdentity_3, Matrix.mul_smul, Matrix.mul_one, c2]
theorem proveClosedDistanceConstraints (o : Prop) {ξ finiteIndexInProof Γ} (h : ∀ f, (∀ α y ζ ζ' Γ', (o → DisjointRenamingCondition e.w D α) → ConstVarSaturationData e N a a' κ α y ζ ζ' Γ' →
    val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ finiteIndexInProof Γ f = 0) : ∃ α y, (o → DisjointRenamingCondition e.w D α) ∧ ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ := by
  obtain ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := sMemEval countableMvPolynomial m m' o (evalElim e.ι ξ finiteIndexInProof Γ) h
  obtain ⟨-, α, u, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩ := mulIdentitySubtype T _ (evalElimEqJ ..) h
  obtain rfl : x = ξ := RingHom.ext fun r => (congrFun h1 r).trans (evalElimIdentity_2 ..)
  obtain rfl : x' = finiteIndexInProof := RingHom.ext fun r => (congrFun h2 r).trans (evalElimIdentity ..)
  obtain ⟨t1, t2, v⟩ := (idealInclusion (logDiscrNonneg countableMvPolynomial) g).1 u
  rw [aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, matrixEqOne_4, matrixEqOne_4, evalElimIdentity_3, Matrix.mul_smul, Matrix.mul_one] at h4
  refine ⟨α, y, v, t1, t2, E, E', o, o', smul_right_injective _ (valuationBound_7 (K := ℂ) (p := p) k) ?_⟩
  beta_reduce
  rw [smul_comm, h3, ← Matrix.smul_mul, h4, Matrix.smul_mul]
theorem vanishingIdealIff (K : Type) [Field K] [CharZero K] (j : e.W →+* K) (x x' Γ) (h : HsInProof e N a a' κ j x x' Γ) :
    (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧ (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), matrixInProof_3.OverSpecOpensData a' i f →
      (∀ r, x r ∈ O) → ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨α₀, -, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := sMemEval countableMvPolynomial m m' False (evalElim j x x' Γ)
    fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim
  obtain ⟨-, z, -, -, h1, h2, h3⟩ := mulIdentity_968 T (i.comp (evalElim j x x' Γ)) fun f u => (congrArg i (h f u)).trans i.map_zero
  have h1 : z.comp ι = i.comp x := RingHom.ext fun r => (h1 r).trans (congrArg i (evalElimIdentity_2 ..))
  have h2 : ∀ r, z (ι' r) = i (x' r) := fun r => (h2 r).trans (congrArg i (evalElimIdentity ..))
  rw [aevalEquivEqMinpoly, aevalEquivEqMinpoly, matrixEqOne_4, RingHom.coe_comp, ← Matrix.map_map, evalElimIdentity_3, Matrix.mul_smul, Matrix.mul_one] at h3
  refine ⟨fun l => isAlgebraicRange i x (a := 1) (b := 1) (h1 ▸ (T.alg _ (.inl ⟨l, rfl⟩)).2 _ z) (by simp) (by simp [h2]), fun l l' =>
    isAlgebraicRange i x (a := p ^ k) (b := p ^ (2 * N)) (h1 ▸ (T.alg _ (.inr ⟨l, l', rfl⟩)).2 _ z) (by simpa using fun h => (mvPolynomialIsHomogeneous.ne_zero h).elim)
      (by simpa using (congrFun₂ h3 l l').symm), fun l f O co u => ?_⟩
  obtain ⟨O', hO⟩ := surjectiveIffValuation i O
  obtain ⟨S, s, t⟩ := T.valuationLePow l f co _ O' z fun r => (RingHom.congr_fun h1 r).symm ▸ (hO _).2 (u r)
  exact ⟨S, s, fun r v => ⟨fun n => (t r v).1 (by rw [h2, n, map_zero]), fun r' => (hO _).1 (by simpa [h2] using (t r v).2 r')⟩⟩
omit countableMvPolynomial m m' in
theorem hclImpl : FiniteIndexCondition := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ countableMvPolynomial _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := proveClosedDistanceConstraints countableMvPolynomial m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := proveClosedDistanceConstraints countableMvPolynomial m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    vanishingIdealIff countableMvPolynomial m m'⟩⟩

end PureShimura.PadicEtaleCharts.MatrixDetCondition
