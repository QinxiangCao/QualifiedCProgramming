theory path_basic
  imports path
begin

context Path_Operations
begin
definition is_path :: "'g \<Rightarrow> 'p \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "is_path g p u v \<longleftrightarrow> path_valid g p \<and> head p = u \<and> tail p = v"
end

context EmptyPath_Operations
begin
definition is_empty_path :: "'p \<Rightarrow> bool" where
  "is_empty_path p \<longleftrightarrow> (\<exists>v. p = empty_path v)"
end

definition interior :: "'v list \<Rightarrow> 'v list" where
  "interior l = butlast (tl l)"

context Path_Operations
begin
definition is_path_through_vset ::
  "'g \<Rightarrow> 'p \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> bool" where
  "is_path_through_vset g p u v vset \<longleftrightarrow>
    is_path g p u v \<and> (\<forall>w \<in> set (interior (vertex_in_path p)). vset w)"

definition is_simple_path :: "'g \<Rightarrow> 'p \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "is_simple_path g p u v \<longleftrightarrow> is_path g p u v \<and> distinct (vertex_in_path p)"
end

end
