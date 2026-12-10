theory NiaCompat
  imports AUXLib.int_auto
begin

method nia_compat = (simp; (presburger | linarith | auto))

end
