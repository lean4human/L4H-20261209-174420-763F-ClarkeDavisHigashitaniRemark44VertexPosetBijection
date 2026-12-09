import Mathlib

open scoped BigOperators

abbrev Remark44.Grid (n : ℕ) := Fin n × Fin 2

/-- Definition 1.1 on the product of the two chains. -/
def Remark44.polytope (n : ℕ) : Set (Remark44.Grid n → ℝ) :=
  {x | (∀ a, 0 ≤ x a) ∧
    ∀ I : Finset (Remark44.Grid n), (∀ ⦃a b⦄, a ≤ b → b ∈ I → a ∈ I) →
      ∑ a ∈ I, x a ≤ (I.card : ℝ)}

abbrev Remark44.Vertices (n : ℕ) :=
  ↥(Set.extremePoints ℝ (Remark44.polytope n))

abbrev Remark44.Saturated (α : Type) [PartialOrder α] :=
  RelSeries ({p : α × α | p.1 ⋖ p.2})

/-- The rank is the common length, in cover steps, of the saturated chains
from the minimum. There are two points at each positive rank through n+1. -/
structure Remark44.Ranks (n : ℕ) (α : Type) [PartialOrder α] where
  minimum : α
  minimum_le : ∀ x, minimum ≤ x
  rank : α → ℕ
  rank_from_chains : ∀ p : Remark44.Saturated α, p.head = minimum → p.length = rank p.last
  rank_le : ∀ x, rank x ≤ n + 1
  two_at_rank : ∀ i : Fin (n + 1), Nonempty ({x : α // rank x = i.val + 1} ≃ Bool)

structure Remark44.Poset (n : ℕ) where
  Carrier : Type
  [order : PartialOrder Carrier]
  [finite : Finite Carrier]
  ranks : Remark44.Ranks n Carrier

instance Remark44.posetOrder {n : ℕ} (p : Remark44.Poset n) : PartialOrder p.Carrier :=
  p.order

def Remark44.orderIsoSetoid (n : ℕ) : Setoid (Remark44.Poset n) where
  r p q := Nonempty (p.Carrier ≃o q.Carrier)
  iseqv := {
    refl p := ⟨OrderIso.refl p.Carrier⟩
    symm := by
      rintro p q ⟨e⟩
      exact ⟨e.symm⟩
    trans := by
      rintro p q r ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩ }

abbrev Remark44.Classes (n : ℕ) := Quotient (Remark44.orderIsoSetoid n)

inductive Remark44.Mark where
  | blank
  | upper
  | lower
  | both
  | diagonal

/-- A lower mark must be resolved by a later upper or both mark before the
next diagonal or the final position of the word. -/
def Remark44.Accept : Bool → List Remark44.Mark → Prop
  | pending, [] => pending = false
  | pending, .blank :: rest => Remark44.Accept pending rest
  | _, .upper :: rest | _, .both :: rest => Remark44.Accept false rest
  | _, .lower :: rest => Remark44.Accept true rest
  | pending, .diagonal :: rest => pending = false ∧ Remark44.Accept false rest

/-- A lower block emits 3, then 4 or 5 per column until the first upper
or both mark. A diagonal emits 3 with no such block. -/
def Remark44.digits : Bool → List Remark44.Mark → List ℕ
  | _, [] => []
  | pending, .blank :: rest => (if pending then 4 else 0) :: Remark44.digits pending rest
  | pending, .upper :: rest => (if pending then 4 else 1) :: Remark44.digits false rest
  | pending, .lower :: rest => (if pending then 5 else 3) :: Remark44.digits true rest
  | pending, .both :: rest => (if pending then 5 else 2) :: Remark44.digits false rest
  | _, .diagonal :: rest => 3 :: Remark44.digits false rest

inductive Remark44.Move (n : ℕ)
  | upper (i : Fin n)
  | lower (i : Fin n)
  | diagonal (i : Fin n)

def Remark44.Move.endpoint {n : ℕ} : Remark44.Move n → Remark44.Grid n
  | .upper i => (i, 0)
  | .lower i | .diagonal i => (i, 1)

def Remark44.Move.next {n : ℕ} (u l : ℕ) : Remark44.Move n → ℕ × ℕ
  | .upper i => (i.val + 1, l)
  | .lower i => (u, i.val + 1)
  | .diagonal i => (i.val + 1, i.val + 1)

def Remark44.Move.weight {n : ℕ} (u l : ℕ) (m : Remark44.Move n) : ℝ :=
  let c := m.next u l
  (c.1 : ℝ) + c.2 - (u : ℝ) - l

/-- Emit upper endpoints as they are read. Emit the waiting lower endpoints
in order before the next diagonal move or at the final position of the word. -/
def Remark44.decodeTagged {n : ℕ} (waiting : List (Fin n)) :
    List (Fin n × Remark44.Mark) → List (Remark44.Move n)
  | [] => waiting.map Remark44.Move.lower
  | (_, .blank) :: rest => Remark44.decodeTagged waiting rest
  | (i, .upper) :: rest => .upper i :: Remark44.decodeTagged waiting rest
  | (i, .lower) :: rest => Remark44.decodeTagged (waiting ++ [i]) rest
  | (i, .both) :: rest => .upper i :: Remark44.decodeTagged (waiting ++ [i]) rest
  | (i, .diagonal) :: rest => waiting.map Remark44.Move.lower ++
      .diagonal i :: Remark44.decodeTagged [] rest

/-- Assign the change in ideal size to the endpoint of each move. -/
noncomputable def Remark44.rowVector {n : ℕ} :
    ℕ → ℕ → List (Remark44.Move n) → Remark44.Grid n → ℝ
  | _, _, [] => 0
  | u, l, m :: rest => Pi.single m.endpoint (m.weight u l) +
      Remark44.rowVector (m.next u l).1 (m.next u l).2 rest

noncomputable def Remark44.vertexOfWord {n : ℕ} (w : List Remark44.Mark) (h : w.length = n) :
    Remark44.Grid n → ℝ :=
  Remark44.rowVector 0 0
    (Remark44.decodeTagged [] (List.ofFn fun i : Fin n => (i, w.get (i.cast h.symm))))

/-- Each column encodes a nonempty subset of the lower pair.
Code 1 selects false, code 2 selects true, and code 3 selects both. -/
abbrev Remark44.CoverMatrix := ℕ × ℕ

/-- In state A the preceding layers distinguish the two current labels.
Digits 0, 1 and 2 lead to S. Digits 3, 4 and 5 lead to A. -/
def Remark44.matrix : Bool → ℕ → Remark44.CoverMatrix
  | _, 0 => (1, 1)
  | false, 1 => (1, 2)
  | true, 1 => (2, 2)
  | _, 2 => (3, 3)
  | false, 3 => (1, 3)
  | true, 3 => (1, 2)
  | _, 4 => (1, 3)
  | _, 5 => (2, 3)
  | _, _ => (0, 0)

def Remark44.coverMatrices (distinguished : Bool) : List ℕ → List Remark44.CoverMatrix
  | [] => []
  | d :: rest =>
      Remark44.matrix distinguished d :: Remark44.coverMatrices (decide (3 ≤ d)) rest

abbrev Remark44.Label (n : ℕ) := Option (Fin (n + 1) × Bool)

def Remark44.HasPredecessor (columns : Remark44.CoverMatrix) (a b : Bool) : Prop :=
  let column := if b then columns.2 else columns.1
  column = (if a then 2 else 1) ∨ column = 3

/-- Edges from the minimum are forced. The matrix at position i represents
the covers from rank i+1 to rank i+2. -/
def Remark44.HasEdge {n : ℕ} (m : List Remark44.CoverMatrix) :
    Remark44.Label n → Remark44.Label n → Prop
  | none, some (j, _) => j.val = 0
  | some (i, a), some (j, b) =>
      j.val = i.val + 1 ∧ Remark44.HasPredecessor ((m[i.val]?).getD (0, 0)) a b
  | _, _ => False

def Remark44.Realizes {n : ℕ} (m : List Remark44.CoverMatrix) (p : Remark44.Poset n) : Prop :=
  ∃ labels : Remark44.Label n ≃ p.Carrier,
    labels none = p.ranks.minimum ∧
    (∀ (i : Fin (n + 1)) (b : Bool), p.ranks.rank (labels (some (i, b))) = i.val + 1) ∧
    ∀ a b, Remark44.HasEdge m a b ↔ labels a ⋖ labels b

/-- The same word reconstructs the real coordinates and specifies the
cover matrices of a representative of the order-isomorphism class. -/
def Remark44.Relates {n : ℕ} (x : Remark44.Vertices n) (q : Remark44.Classes n) : Prop :=
  ∃ (w : List Remark44.Mark) (h : w.length = n) (p : Remark44.Poset n),
    Remark44.Accept false w ∧
    x.val = Remark44.vertexOfWord w h ∧
    Remark44.Realizes (Remark44.coverMatrices false (Remark44.digits false w)) p ∧
    Quotient.mk (Remark44.orderIsoSetoid n) p = q

/-- Clarke, Davis and Higashitani, Remark 4.4. The maps have the specified
column-word and cover-matrix graph and satisfy both inverse laws. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    ∃ (forward : Remark44.Vertices n → Remark44.Classes n)
      (backward : Remark44.Classes n → Remark44.Vertices n),
      Function.LeftInverse backward forward ∧
      Function.RightInverse backward forward ∧
      ∀ x q, forward x = q ↔ Remark44.Relates x q
