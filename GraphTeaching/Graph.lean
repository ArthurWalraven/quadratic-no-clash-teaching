import Mathlib.Data.Fintype.Basic

namespace GraphTeaching

/-- Undirected simple graph of girth at least five with a color on each edge. Every
color occurs at least twice at each vertex. Every vertex coloring has a matching edge. -/
structure ColoredGraph (L : Type) where
  Vertex : Type
  [finiteVertex : Fintype Vertex]
  [hasVertex : Nonempty Vertex]
  color : Vertex → Vertex → Option L
  loop (v : Vertex) : color v v = none
  symm (u v : Vertex) : color u v = color v u
  triangle {v u w : Vertex} : color v u ≠ none → color v w ≠ none → color u w = none
  common {u w x y : Vertex} : u ≠ w →
    color x u ≠ none → color x w ≠ none → color y u ≠ none → color y w ≠ none → x = y
  two (v : Vertex) (c : L) : ∃ u w, u ≠ w ∧ color v u = some c ∧ color v w = some c
  matching (a : Vertex → L) : ∃ u v, u ≠ v ∧ color u v = some (a u) ∧ a u = a v

attribute [instance] ColoredGraph.finiteVertex ColoredGraph.hasVertex

end GraphTeaching
