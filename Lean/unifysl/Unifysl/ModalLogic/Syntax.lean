import Unifysl.PropositionalLogic.Syntax

namespace Unifysl

class ModalLanguage (L : Language.{u}) where
  boxp : @Language.expr L → @Language.expr L

@[match_pattern] abbrev Build_ModalLanguage (L : Language.{u}) := @ModalLanguage.mk L

export ModalLanguage (boxp)

def diamondp {L : Language.{u}} [NegLanguage L] [ModalLanguage L]
    (x : @Language.expr L) : @Language.expr L := negp (boxp (negp x))

namespace ModalLanguageNotation
scoped prefix:65 "□" => boxp
scoped prefix:65 "◇" => diamondp
end ModalLanguageNotation

end Unifysl
